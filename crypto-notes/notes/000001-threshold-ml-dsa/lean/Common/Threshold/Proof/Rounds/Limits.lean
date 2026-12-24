import Common.Threshold.Proof.Rounds.Prober
import Common.Threshold.Proof.Rounds.Obedience
import Common.Threshold.Proof.Rounds.Form
/-! # Proofs for the form of a claim and for the limits of the goals -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {K : Coordinator S} {s : ℕ} {w : Log S} {r : Record S}
  {l : List (Record S)} {M : Model S} {g : Config S}
theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun y => ih y (h y) (h' y)
/-- A property of the picks and the verdicts holds of the last record of each life. -/
theorem life_last (B : Cheaters S) (pub) {P : List (Record S) → Task τ → Prop} {V : Record S → Prop} (hP : B.Picks P)
    (hV : ∀ t m b u l, Leaves (fun y => V ⟨t, y.2.2.2, y.1.1⟩) ((K.lead pub B.name t m).serve (K.host B pub t l) (b, u, []))) :
    ∀ n m b u l, (∀ r l', l = r :: l' → P l' r.task ∧ V r) → Leaves (fun l => ∀ r l', l = r :: l' → P l' r.task ∧ V r) (K.life B pub n m b u l)
  | 0, _, _, _, _, h => h
  | n + 1, m, b, u, l, _ => leaves_bind _ _ (leaves_mono _ (leaves_serve_result (hP l b) _ u) fun ⟨⟨t, b⟩, u⟩ ht =>
      leaves_bind _ _ (leaves_mono _ (hV t m b u l) fun ⟨⟨v, m⟩, b, u, rs⟩ hv =>
        life_last B pub hP hV n m b u _ fun _ _ e => by cases e; exact ⟨ht, hv⟩))
theorem picksBind : PicksBind := by
  intro τ O RO S K B M E C n P Q hP
  refine pr_zero E _ (leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun z => leaves_mono _ (leaves_serve_result
    (life_last (K := K) (V := fun _ => True) B z.1 hP (fun _ _ _ _ _ => leaves_all _ fun _ => trivial) n _ _ _ [] nofun) _ _)
    fun ⟨l, c⟩ h => ?_)))
  obtain _ | ⟨r, l⟩ := l
  · exact id
  · exact leaves_bind _ _ (leaves_all _ fun d => leaves_bind _ _ (leaves_map _ _ (leaves_all _ fun _ q => q.2.2.2 (h r l rfl).1)))
/-- A goal with a plain condition is won on a record. -/
theorem won {P : Log S → Record S → List (Record S) → Prop → Prop} {d : Prop} (hd : K.done s M g.log r l = pure d)
    (hs : r.task.Safe M g.log) (ha : Authentic g.log (r :: l)) (hp : P g.log r l d) :
    Leaves id (K.goal s M (fun w r l d => pure (P w r l d)) (r :: l) g) := by
  simp only [Coordinator.goal, hd]; exact ⟨hs, fun _ => ha, hp⟩
/-- A goal is not won on a record if its condition fails. -/
theorem lost {P : Log S → Record S → List (Record S) → Prop → Prop} (h : ∀ d, ¬ P g.log r l d) :
    Leaves Not (K.goal s M (fun w r l d => pure (P w r l d)) (r :: l) g) :=
  leaves_bind _ _ (leaves_all _ fun d => leaves_bind _ _ fun q => h d q.2.2)
theorem unannounced (hv : r.verdict.key = none) (hn : ∀ h P m, r.task ≠ .sign h P m) (hp : ∀ h P, r.task ≠ .prepare h P) :
    K.done s M w r l = pure False := by
  have : ∀ Q : Holding τ → Finset τ.Card → Prop, (∃ h D, K.Whole s w r l h D ∧ Q h D) = False :=
    fun Q => eq_false fun ⟨h, D, ⟨⟨_, a, _⟩, _⟩, _⟩ => by rw [hv] at a; cases a
  unfold Coordinator.done
  split
  exacts [absurd ‹_› (hn _ _ _), absurd ‹_› (hp _ _), by rw [this]]
theorem on_time (k : ∀ f ∈ (r :: l).flatMap Record.frames, f.Kept) (c) : ¬ K.Late r l c := by
  rintro (⟨f, a, _, b⟩ | ⟨_, q, hq, f, a, _, b⟩)
  · exact b (k f (by simp [a]))
  · exact b (k f (List.mem_flatMap.2 ⟨q, by simp [hq], a⟩))
theorem unexcused_of {c} (own : ∀ i run x o n, .step i run x o n ∈ w.events → K.link run = s) : ¬ K.Excused s w r c :=
  fun ⟨⟨_, _, _, _, _, a, b⟩, _⟩ => a (own _ _ _ _ _ b)
theorem protects_along {h : Holding τ} (b : w.Born h) (f : M.Fit w h)
    (n : ∀ i run h' c a, w.Started i run (.reshare h' c a) → M.Fit w ⟨h.key, c⟩) : M.Protects w false h := by
  refine ⟨b, fun h' r => ?_⟩
  have : h'.key = h.key ∧ M.Fit w h' := by
    induction r with
    | first => exact ⟨rfl, f⟩
    | next _ a ih => obtain ⟨_, c, _, i, _, run, a⟩ := a; exact ⟨ih.1, ih.1 ▸ n _ _ _ _ _ a⟩
  exact this.2
theorem moved_away {h h' P c P' D x} (t : r.task = .reshare h P c P') (m : r.Made w h' D) (ne : c ≠ h.com) : ¬ Holds w (r :: l) h x := by
  rintro (⟨D', ⟨⟨_, a | ⟨_, a⟩, _⟩, _⟩, _⟩ | ⟨k, _⟩)
  · rw [t] at a; cases a; exact ne rfl
  · rw [t] at a; cases a
  · exact (k h' D m).2 (h, P) (by rw [t]; rfl) rfl
end

theorem formIsCheap : FormIsCheap := fun _ _ _ _ _ B _ C n keep => ⟨Form.refused_zero B C n, Form.misled_zero B C n keep⟩
theorem lawBinds : LawBinds := by
  intro τ O RO S K M
  refine ⟨fun need pub t P due h has => ?_, fun s w r l c b no hc => ⟨fun ⟨⟨⟨i, e, _⟩, _⟩, _⟩ => no i e,
    by simpa using hc, by simp, c, mem_singleton_self _, .inl fun ⟨⟨i, e, _⟩, _⟩ => no i e⟩, fun keep E aims ε =>
    ⟨fun h ⟨law, _⟩ => ?_, fun cl a m B C n => cl.2 B C n _ (.tail _ (.tail _ (List.mem_map.2 ⟨a, m, rfl⟩)))⟩⟩
  · rcases h with ⟨x, hx, lt⟩ | ⟨x, hx, lt⟩
    · exact absurd ((has.1 x hx).trans (card_le_of _ fun c hc _ => due.1 x hx hc)) (not_le.2 lt)
    · exact absurd ((has.2 x hx).trans (card_le_of _ fun c hc _ => due.2.1 x hx hc)) (not_le.2 lt)
  · obtain ⟨z, hz⟩ := (E.law S.setup).support_nonempty
    obtain ⟨a, b⟩ := leaves_law E law z hz
    rcases h z.1 with ⟨⟨h, gv⟩, all⟩ | ⟨c, k, p, le, bad⟩
    · obtain ⟨h', gv', -, e⟩ := a h gv
      obtain ⟨c, hc, no⟩ := all h' gv'
      obtain ⟨i, e⟩ := (mem_filter.1 (e ▸ hc)).2
      exact no i e
    · obtain ⟨x, y⟩ := b c k p le
      rcases bad with q | ⟨u, hu, q | q⟩
      exacts [q x, absurd (y u hu).1 (not_le.2 q), absurd (y u hu).2 (not_le.2 q)]

theorem refusalsExcused : RefusalsExcused := by
  intro τ O RO S K M s g r l w Owes
  refine ⟨fun k Q h D nw m tk er => ?_, fun i run x o n a b c hc ex => ?_, fun need k J h => ?_,
    fun h Q a i f hf t e st no => ?_⟩
  · have : ∃ h D, K.Whole s w r l h D ∧ (M.mobile → ∀ x ∈ r.task.old, x.1 ≠ h → ∀ c ∈ x.2, K.Ready s w r l c →
        w.Party c fun i => ∃ run, w.Noted i run (.erased x.1)) :=
      ⟨h, D, ⟨m, fun c hc rd => tk c (by simpa [nw] using hc) ⟨rd.1.1, rd.1.2.2, rd.2⟩⟩, fun _ x hx _ c hc rd =>
        er x hx c hc ⟨rd.1.1, rd.1.2.2, rd.2⟩ (by
          have := rd.1.2.1 x hx hc
          unfold Record.Had at this
          split at this
          · next e => rw [e] at nw; cases nw
          · exact this)⟩
    unfold Coordinator.done
    split
    · next e => rw [e] at nw; cases nw
    · trivial
    · exact this
  · have na : ¬ K.Able s w r l c := fun q => q.2.2 ⟨⟨i, run, x, o, n, a, b⟩, ex⟩
    exact ⟨na, stands_silent hc (.inr (.inl na))⟩
  · refine leaves_bind _ _ (leaves_all _ fun d => leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun out => ?_)))
    rintro ⟨-, -, -, -, -, -, fs, old, -⟩
    rcases h with ⟨x, hx, i, run, c, a, st⟩ | ⟨q, hq, f, hf, a, b⟩
    exacts [(old x hx).2 _ _ _ _ st, b (fs f (List.mem_flatMap.2 ⟨q, hq, hf⟩) a).2]
  · unfold Record.Took
    rw [t]
    exact ⟨i, e, f.input.1, _, ⟨a, .inl rfl⟩, st, no, rfl, f, hf, rfl, rfl⟩

theorem spentKeyFails : SpentKeyFails := by
  intro τ O RO S K M s g r l h P m t past gv sg sub le safe cl kept own no
  have nm : ∀ l : List (Record S), (∀ q ∈ l, ∃ h P m, q.task = .sign h P m) → ∀ c, Holds g.log l h c := by
    intro l a c
    induction l with
    | nil => exact gv
    | cons q l ih =>
      obtain ⟨_, _, _, e⟩ := a q List.mem_cons_self
      refine .inr ⟨fun h' D ⟨⟨_, b, _⟩, _⟩ => ?_, ih fun q' hq => a q' (List.mem_cons_of_mem _ hq)⟩
      rw [e] at b; rcases b with b | ⟨_, b⟩ <;> cases b
  refine won (P := fun w r l d => K.Due w.pub r.task ∧ r.task.Has {} ∧ (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧ ¬ d)
    (d := False) (by simp only [Coordinator.done, t, no]; rfl) safe (fun f hf _ => .inl (kept f hf))
    ⟨?_, ?_, fun c hc => ⟨⟨cl c (by rwa [t, sign_parties] at hc), fun x hx _ => ?_, unexcused_of own⟩, on_time kept c⟩, id⟩
  · rw [t]; exact ⟨fun x hx => by cases hx; exact sub, nofun, sg⟩
  · rw [t]; exact ⟨fun x hx => by cases hx; simpa using le, nofun⟩
  · rw [t] at hx; cases hx; simp only [Record.Had, t]; exact nm l past c

namespace Copier
variable {X Y : Type} {g : X → Y} {p : PMF X}
def Copied (r : Record (empty g p)) : Prop := r.rounds = [] ∧ r.verdict.found = [] ∧ r.verdict.key = none ∧
  ∀ h P m, r.task = .sign h P m → r.verdict.sig = some m.2
theorem zero (B : Cheaters (empty g p)) (M : Model (empty g p)) (E C n)
    (P : ℕ → Log (empty g p) → Record (empty g p) → List (Record (empty g p)) → Prop → Prog Empty (fun _ => Unit) Prop)
    (h : ∀ w r l (d : Prop), Copied r → ((copier g p).Due w.pub r.task → d) → Leaves Not (P B.name w r l d)) :
    (copier g p).adv B M E C n (fun s => (copier g p).goal s M (P s)) = 0 := by
  have kl : Keyless (empty g p) := fun _ _ _ _ _ => by simp [Leaves]
  have cp : Leaves (fun y => ∀ r l', y.1 = r :: l' → True ∧ Copied r) (M.play C ((copier g p).beside B n)) :=
    leaves_bind _ _ (leaves_all _ fun z => leaves_serve_result (life_last (P := fun _ _ => True) B z.1
      (fun _ _ => leaves_all _ fun _ => trivial) (fun t _ _ _ _ => by cases t <;> exact ⟨rfl, rfl, rfl, by rintro _ _ _ ⟨⟩ <;> rfl⟩)
      n _ _ _ [] nofun) _ _)
  refine pr_zero E _ (leaves_bind _ _ (leaves_mono _ (leaves_and cp (noKey_play kl M C _)) fun ⟨l, c⟩ ⟨q, nk⟩ => ?_))
  obtain _ | ⟨⟨t, rs, v⟩, l⟩ := l
  · exact id
  have q := (q _ _ rfl).2
  by_cases safe : t.Safe M c.log
  swap
  · exact leaves_bind _ _ (leaves_all _ fun d => leaves_bind _ _ (leaves_all _ fun _ k => safe k.1))
  refine leaves_bind _ _ (leaves_mono (P := fun d => (copier g p).Due c.log.pub t → d) _ ?_ fun d hd =>
    leaves_bind _ _ (leaves_mono _ (h _ _ l d q hd) fun _ n k => n k.2.2))
  cases t with
  | sign h P m =>
    obtain ⟨_, ⟨h', e, born, _⟩, _⟩ := safe.2.2 (h, P) rfl
    have k : h.key = c.log.pub := by
      rcases born with b | ⟨_, _, _, _, _, _, _, b⟩
      · rw [← e, show h' = holding c.log.pub from b]; rfl
      · exact (nk _ _ _ b).elim
    simp only [Coordinator.done, show v.sig = _ from q.2.2.2 h P m rfl]
    exact fun d => d.2.2.trans k.symm
  | prepare => exact fun _ => trivial
  | _ => exact fun d => d.2.2.elim
end Copier
open Copier in
theorem copierPasses : CopierPasses := by
  intro X Y _ g p E K M
  refine ⟨fun k keep J => ⟨fun x => ⟨Form.carried fun c => ⟨c, rfl⟩, ?_⟩, fun B C n win hw => le_of_eq ?_⟩,
    fun k C A => pr_zero E _ (leaves_bind _ _ (leaves_all _ fun _ ⟨⟨_, h, _⟩, _⟩ => nomatch h)), fun C s hC => ?_,
    fun B C n => goal_mono (fun w r l d _ ⟨_, du, _, _, ⟨h, m, t⟩, _⟩ => ⟨h, _, m, t, by have := du.2.2; rwa [t] at this⟩) E C _⟩
  · rintro c (⟨y, e⟩ | e | e) _ _
    · cases e; simp [M, Model.static, Aim.needs]
    all_goals exact e.elim
  · simp only [List.map_cons, List.map_nil, Aim.goal, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zero B M E C n _ fun _ _ _ _ q _ b => by simp [Record.frames, q.1] at b
    · exact zero B M E C n _ fun _ _ _ _ q _ b => by simp [q.2.2.1] at b
    · exact zero B M E C n _ fun _ _ _ _ _ a b => b.2.2.2 (a b.1)
    · exact zero B M E C n _ fun _ _ _ _ _ a b => b.2.2 (a b.1)
    · exact zero B M E C n _ fun _ _ _ _ q a b => b.2.2.1.elim (fun k => k (a b.2.1)) (by simp [q.1])
    · exact zero B M E C n _ fun _ _ _ _ q _ b => by simp [q.2.1] at b
    · exact zero B M E C n _ fun _ _ _ _ _ a b => b.2.2.1 (a b.1)
    · exact zero B M E C n _ fun _ _ _ _ _ a => leaves_bind _ _ (leaves_all _ fun _ b => b.2.2.2.1 (a b.2.1))
  · refine pr_one _ _ fun x => ?_
    have inv : g (invFun g (g x)) = g x := invFun_eq ⟨x, rfl⟩
    refine ⟨safe_of (C := C) (k := ⟨2, univ, 0⟩) (fun _ _ e => e) (by simp [Log.Corrupt]) (.inr ⟨_, _, rfl, rfl⟩) (fun c _ => ⟨c, rfl⟩)
      ?_ (by simp) (by simp [Log.Started]), fun _ => nofun, fun _ _ _ x => x.elim,
      ⟨fun y hy => by cases hy; exact subset_rfl, nofun, inv⟩, ⟨fun y hy => by cases hy; simp [holding], nofun⟩, inv,
      ⟨_, _, rfl⟩, by simp [obedient], fun c _ => ⟨⟨c, rfl, trivial⟩, fun q => ⟨q, fun y hy _ => by cases hy; rfl, fun z => z.2⟩⟩⟩
    have : ({c ∈ (univ : Finset (Fin 3)) | Bad (empty g p) C (g x) c} : Finset (Fin 3)) = C := by ext c; simp [Bad]
    simp only [M, Model.static]; rw [this]; omega

namespace Thin
variable {O : Type} {RO : O → Type} {S : Scheme types O RO} {o : S.Out} (hc : ∀ p i, S.card p i = i)
include hc
theorem clean (x) : (log S o).Clean x ↔ x ≠ 6 := by simp [Log.Clean, Log.Party, hc, log, Log.Corrupt]
theorem took (x h) (t : (move S o).Took (log S o) h x) : x = 3 := by
  obtain ⟨i, e, _, _, _, ⟨_, _, k⟩, _⟩ := t
  simp [log] at k; rw [← e, hc, k.1]
theorem made : (move S o).Made (log S o) ⟨(), new⟩ new.parties := by
  refine ⟨⟨_, .inl rfl, subset_rfl⟩, rfl, by rintro _ ⟨⟩; rfl, subset_rfl,
    le_trans (by decide : 2 ≤ #({3, 6} : Finset (Fin 7))) (card_le_card fun x hx => mem_filter.2 ?_)⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨by decide, fun _ => ⟨3, hc _ _, 0, .reshare old new (), ⟨(), .inr ⟨_, rfl⟩⟩, ⟨o, _, List.mem_cons_self⟩,
      ⟨_, o, _, List.mem_cons_self, by simp⟩, ⟨rfl, rfl⟩, _, List.mem_cons_self, rfl, rfl⟩⟩
  · obtain rfl := mem_singleton.1 hx
    exact ⟨by decide, fun q => absurd rfl ((clean hc _).1 q)⟩
end Thin
open Thin in
theorem thinMoveMisleads : ThinMoveMisleads := by
  intro O RO S o K s st sh hc gv M
  have few : ∀ (c : Committee types) (P : Fin 7 → Prop) (i : DecidablePred P), c.T = 2 → (∀ x, P x → x = 6) →
      M.tolerates c (@filter _ P i c.parties) := fun c P i e h => by
    have := card_le_of (s := c.parties) (i := i) {6} fun x _ q => mem_singleton.2 (h x q)
    simp only [M, Model.static, e, card_singleton] at this ⊢; omega
  have fitting : ∀ c : Committee types, c.T = 2 → M.Fitting (log S o) c := fun c e =>
    few c _ _ e fun x q => not_not.1 fun n => q ((clean hc x).2 n)
  have fit : ∀ h : Holding types, h.com.T = 2 → M.Fit (log S o) h := fun h e => few h.com _ _ e fun x q => not_not.1 fun n =>
    q ⟨((clean hc x).2 n).1, fun ⟨i, a, b, _⟩ => ((clean hc x).2 n).2 ⟨i, a, b⟩⟩
  have stt : ∀ i run h c a, (log S o).Started i run (.reshare h c a) → h = old ∧ c = new := by
    rintro i run h c a ⟨_, _, e⟩; simp [log] at e; exact ⟨e.2.2.1.1, e.2.2.1.2⟩
  have late₀ : ∀ c : Fin 7, c = 4 ∨ c = 5 → K.Late (move S o) [] c := fun c q => .inl
    ⟨⟨c, ask S, none, none⟩, by rcases q with rfl | rfl <;> simp [move, Record.frames], rfl, by simp [Frame.Kept]⟩
  refine ⟨made hc, fun c m => .inl ⟨_, made hc, m⟩, lost fun _ ⟨x, hx, n⟩ => ?_, fun rem => ⟨⟨⟨fun a b e => by rwa [hc, hc] at e, by rintro _ ⟨⟩; exact fitting _ rfl, ?_⟩,
    fun _ f hf cl => ?_, _, rfl, fun ⟨h, _, le⟩ => ?_⟩, fun r h P t hh due has => ?_⟩⟩
  · have t3 : (move S o).Took (log S o) ⟨(), new⟩ 3 := ⟨3, hc _ _, 0, .reshare old new (), ⟨(), .inr ⟨_, rfl⟩⟩,
      ⟨o, _, List.mem_cons_self⟩, ⟨_, o, _, List.mem_cons_self, by simp⟩, ⟨rfl, rfl⟩, _, List.mem_cons_self, rfl, rfl⟩
    have on3 : ¬ K.Late (move S o) [] 3 := by
      rintro (⟨f, hf, e, k⟩ | ⟨_, q, hq, _⟩)
      · simp [move, Record.frames] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact k rfl
        all_goals cases e
      · cases hq
    obtain rfl : x = ((), new.parties) := by cases hx; rfl
    refine n ⟨⟨(), new⟩, ⟨made hc, fun c m rd => ⟨m, ?_⟩⟩,
      card_pos.2 ⟨3, mem_filter.2 ⟨by decide, (clean hc 3).2 (by decide), .inl t3, fun _ => on3⟩⟩⟩
    have m : c ∈ new.parties := m
    have a := mt (late₀ c) rd.2
    have b := (clean hc c).1 rd.1.1
    simp only [new, mem_insert, mem_singleton] at m
    obtain rfl : c = 3 := by tauto
    exact t3
  · rintro _ ⟨⟩
    exact ⟨fitting _ rfl, ⟨old, rfl, protects_along (.inl gv) (fit _ rfl) fun i run h c a q => (stt _ _ _ _ _ q).2 ▸ fit _ rfl⟩,
      fun i run h c a q _ => (stt _ _ _ _ _ q).1 ▸ fit _ rfl⟩
  · simp [move, Record.frames] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr rfl, absurd rfl ((clean hc _).1 cl)]
  · exact absurd (le.trans (card_le_of {3} fun x _ q => mem_singleton.2 (q.2.1.elim (took hc x h) fun m =>
      absurd (.inl m) (q.2.2 rem)))) (by simp)
  · have late : ∀ c, c = 4 ∨ c = 5 → K.Late r [move S o] c := fun c q => .inr ⟨rem, _, List.mem_cons_self,
      ⟨c, ask S, none, none⟩, by rcases q with rfl | rfl <;> simp [move, Record.frames], rfl, by simp [Frame.Kept]⟩
    have := (has.1 (h, P) (by rw [t]; rfl)).trans (card_le_of {3} fun x hx a => ?_)
    · rcases hh with rfl | rfl <;> simp [old, new] at this
    rcases hh with rfl | rfl
    · have := a.1.2.1 (old, P) (by rw [t]; rfl) hx
      simp only [Record.Had, t] at this
      exact absurd this (moved_away rfl (made hc) (by simp [old, new]))
    · have m := due.1 (⟨(), new⟩, P) (by rw [t]; rfl) hx
      have := mt (late x) a.2; have := (clean hc x).1 a.1.1
      simp only [new, mem_insert, mem_singleton] at m ⊢; tauto

namespace Leaving
variable {w : Log scheme}
theorem party_iff {c P} : w.Party c P ↔ P c := ⟨fun ⟨_, a, b⟩ => by cases a; exact b, fun h => ⟨c, rfl, h⟩⟩
theorem clean_toy {c} : w.Clean c ↔ ¬ w.Corrupt c := by simp [Log.Clean, party_iff]
theorem bears (j : Fin 4) {P : Fin 4 → Prop} {i : DecidablePred P} (h : ¬ P j) :
    model.tolerates (heldBy j).com (@filter _ P i (heldBy j).com.parties) := by
  rw [filter_false_of_mem fun x hx => by rwa [show x = j from mem_singleton.1 hx]]
  exact ⟨Nat.one_pos, le_rfl⟩
theorem fit (j : Fin 4) (h : w.Corrupt j → ∃ run, w.Noted j run (.erased (heldBy j))) : model.Fit w (heldBy j) :=
  bears j (not_not.2 ⟨⟨j, rfl, trivial⟩, fun ⟨i, e, a, b⟩ => by cases e; exact b ⟨trivial, h a⟩⟩)
theorem made {i j run} (h : .step j run (.inl (toward i j)) true got ∈ w.events) : (move i j run).Made w (heldBy j) {j} :=
  ⟨⟨{j}, .inl rfl, subset_rfl⟩, rfl, by rintro _ ⟨⟩; rfl, subset_rfl, card_pos.2 ⟨j, mem_filter.2 ⟨by simp, fun _ =>
    ⟨j, rfl, run, toward i j, ⟨(), .inr ⟨_, rfl⟩⟩, ⟨_, _, h⟩, ⟨_, _, _, h, by simp [heldBy]⟩, ⟨rfl, rfl⟩,
      kept j run (.inl (toward i j)) true got, by simp [move, Record.frames], rfl, rfl⟩⟩⟩⟩
/-- The key is protected and its sources are fit, if all holdings are and each move is one of the toy's. -/
theorem guarded_key (ft : ∀ j, model.Fit w (heldBy j)) (st : ∀ i run h c a, w.Started i run (.reshare h c a) →
    ∃ j k, h = heldBy j ∧ c = (heldBy k).com) : model.Protects w false (heldBy 0) ∧
      ∀ i run h c a, w.Started i run (.reshare h c a) → h.key = 0 → model.Fit w h :=
  ⟨protects_along (.inl rfl) (ft 0) fun _ _ _ _ _ q => let ⟨_, k, _, e⟩ := st _ _ _ _ _ q; e ▸ ft k,
    fun _ _ _ _ _ q _ => let ⟨j, _, e, _⟩ := st _ _ _ _ _ q; e ▸ ft j⟩
end Leaving
open Leaving in
theorem moveBackFails : MoveBackFails := by
  intro K s v own mv past
  refine ⟨by simp [toward, heldBy], ?_, by simp [Log.Corrupt, state], made (by simp [state, steps]), (guarded_key (fun j => fit j fun q => ?_) ?_).1⟩
  · set g := state ([.step 1 9 (.inl (toward 2 1)) false [], .step 2 9 (.inl (toward 2 1)) true []] ++ past) with hg
    have nc : ∀ i, ¬ g.log.Corrupt i := by simp [Log.Corrupt, hg, state, past, steps]
    have kp : ∀ f ∈ [back v, move 1 2 4, move 0 1 1].flatMap Record.frames, f.Kept := by
      simp [back, move, Record.frames, Frame.Kept]
    have gk := guarded_key (w := g.log) (fun j => fit j fun q => (nc j q).elim) (by
      rintro i run h c a ⟨o, n, e⟩
      simp [hg, state, past, steps, toward] at e
      rcases e with e | e | e | e | e | e <;> exact ⟨_, _, e.2.2.1.1, e.2.2.1.2⟩)
    have ft : ∀ j, model.Fitting g.log (heldBy j).com := fun j => bears j (not_not.2 (clean_toy.2 (nc j)))
    have rd : ∀ c, K.Ready s g.log (back v) [move 1 2 4, move 0 1 1] c := fun c =>
      ⟨⟨clean_toy.2 (nc c), ?_, unexcused_of fun i run x o n h => own run ?_⟩, on_time kp c⟩
    rotate_left
    · rintro _ ⟨⟩ hc
      exact .inl ⟨{2}, made (by simp [hg, state, past, steps]), hc⟩
    · simp [hg, state, past, steps] at h ⊢
      rcases h with h | h | h | h | h | h | h | h <;> simp [h.2.1]
    have un : K.done s model g.log (back v) [move 1 2 4, move 0 1 1] = pure False := congrArg pure (eq_false fun ⟨h, D, ⟨_, wh⟩, _⟩ => by
      obtain ⟨i, ⟨⟩, run, y, -, -, ⟨x, o, n, e, k⟩, -, f, hf, -, rfl⟩ := (wh 1 (mem_singleton_self _) (rd 1)).2
      simp [back, Record.frames] at hf
      rcases hf with rfl | rfl <;> simp [hg, state, past, steps] at e <;> simp [e] at k)
    refine won (P := fun w r l d => K.Due w.pub r.task ∧ r.task.Has {} ∧ (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧ ¬ d)
      un ⟨fun _ _ e => e, by rintro _ ⟨⟩; exact ft 1, by rintro _ ⟨⟩; exact ⟨ft 2, ⟨heldBy 0, rfl, gk.1⟩, gk.2⟩⟩
      (fun f hf _ => .inl (kp f hf)) ⟨⟨by rintro _ ⟨⟩; exact subset_rfl, by rintro _ ⟨⟩; exact subset_rfl, mv⟩,
        ⟨by rintro _ ⟨⟩; simp [heldBy], by rintro _ ⟨⟩; simp [heldBy]⟩,
        fun c _ => rd c, id⟩
  · obtain rfl : j = 1 := by simpa [Log.Corrupt, state, past, steps] using q
    exact ⟨4, .inr (heldBy 1), true, [.erased (heldBy 1)], by simp [state, past, steps], by simp⟩
  · rintro i run h c a ⟨o, n, e⟩
    simp [state, past, steps, toward] at e
    rcases e with e | e | e | e | e | e <;> exact ⟨_, _, e.2.2.1.1, e.2.2.1.2⟩
namespace Late
variable {O : Type} {RO : O → Type} {S : Scheme types O RO} {o : S.Out} (hc : ∀ p i, S.card p i = i)
include hc
theorem cleanX (x) : (logX S o).Clean x ↔ x ≠ 3 := by simp [Log.Clean, Log.Party, hc, logX, Log.Corrupt]
theorem cleanY (x) : (logY S o).Clean x ↔ x ≠ 2 := by simp [Log.Clean, Log.Party, hc, logY, Log.Corrupt]
end Late
open Late in
theorem lateHolderCounts : LateHolderCounts := by
  intro O RO S o K s st sh hc M
  refine ⟨rfl, ?_, fun forget => ?_⟩
  · have tk : ∀ c, c ≠ 3 → (recX S o).Took (logX S o) ⟨(), com⟩ c := fun c h => by
      have h : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 4, c ≠ 3 → c = 0 ∨ c = 1 ∨ c = 2) c h
      exact ⟨c, hc _ _, 0, .keygen com (), ⟨(), .inl rfl⟩, ⟨o, [.key ()], by rcases h with rfl | rfl | rfl <;> simp [logX]⟩,
        ⟨.inl (.keygen com ()), o, [.key ()], by rcases h with rfl | rfl | rfl <;> simp [logX], by simp⟩, rfl, kept S o c,
        by rcases h with rfl | rfl | rfl <;> simp [recX, Record.frames], rfl, rfl⟩
    rintro ⟨-, -, -, -, n⟩
    exact n ⟨⟨(), com⟩, univ, ⟨⟨⟨univ, .inl rfl, subset_rfl⟩, rfl, nofun, subset_univ _, le_trans (by decide : 3 ≤ #(univ : Finset (Fin 4)))
      (card_le_card fun c _ => mem_filter.2 ⟨mem_univ _, fun cl => tk c ((cleanX hc c).1 cl)⟩)⟩,
      fun c _ rd => ⟨mem_univ _, tk c ((cleanX hc c).1 rd.1.1)⟩⟩, fun _ => nofun⟩
  have tk : ∀ c, c = 0 ∨ c = 1 → (recY S o).Took (logY S o) ⟨(), com⟩ c := fun c h =>
    ⟨c, hc _ _, 0, .keygen com (), ⟨(), .inl rfl⟩, ⟨o, [.key ()], by rcases h with rfl | rfl <;> simp [logY]⟩,
      ⟨.inl (.keygen com ()), o, [.key ()], by rcases h with rfl | rfl <;> simp [logY], by simp⟩, rfl, kept S o c,
      by rcases h with rfl | rfl <;> simp [recY, Record.frames], rfl, rfl⟩
  have late : (recY S o).Missed 3 := ⟨⟨3, ask S, none, none⟩, by simp [recY, Record.frames], rfl, by simp [Frame.Kept]⟩
  refine lost fun _ ⟨x, hx, no⟩ => no ⟨⟨(), com⟩, ⟨⟨⟨univ, .inl rfl, subset_univ _⟩, by cases hx; rfl, nofun, subset_univ _, ?_⟩,
    fun c _ rd => ?_⟩, ?_⟩
  · cases hx
    refine le_trans (by decide : 3 ≤ #({0, 1, 2} : Finset (Fin 4))) (card_le_card fun c h => mem_filter.2 ⟨mem_univ _, fun cl => tk c ?_⟩)
    have := (cleanY hc c).1 cl; simp at h; tauto
  · cases hx
    refine ⟨mem_univ _, tk c ?_⟩
    have a := (cleanY hc c).1 rd.1.1; have b : c ≠ 3 := fun e => rd.2 (.inl (e ▸ late))
    exact (by decide : ∀ c : Fin 4, c ≠ 2 → c ≠ 3 → c = 0 ∨ c = 1) c a b
  · cases hx
    refine le_trans (by decide : 3 ≤ #({0, 1, 3} : Finset (Fin 4))) (card_le_card fun c h => mem_filter.2 ⟨mem_univ _,
      (cleanY hc c).2 (by rintro rfl; revert h; decide), ?_, fun q => (forget q).elim⟩)
    simp at h; rcases h with rfl | rfl | rfl
    exacts [.inl (tk _ (.inl rfl)), .inl (tk _ (.inr rfl)), .inr late]

namespace Unerased
variable {O : Type} {RO : O → Type} {S : Scheme types O RO} {o : S.Out} (hc : ∀ p i, S.card p i = i)
theorem late : (move S o).Missed 4 := ⟨held S, by simp [move, Record.frames], rfl, by simp [Frame.Kept]⟩
include hc
theorem clean (x) : (log S o).Clean x := by simp [Log.Clean, Log.Party, hc, log, Log.Corrupt]
theorem tk (c) (h : c = 2 ∨ c = 3) : (move S o).Took (log S o) ⟨(), new⟩ c :=
  ⟨c, hc _ _, 0, cmd, ⟨(), .inr ⟨_, rfl⟩⟩, ⟨o, [.key ()], by rcases h with rfl | rfl <;> simp [log]⟩,
    ⟨.inl cmd, o, [.key ()], by rcases h with rfl | rfl <;> simp [log], by simp⟩, ⟨rfl, rfl⟩, kept S o c [.key ()],
    by rcases h with rfl | rfl <;> simp [move, Record.frames], rfl, rfl⟩
theorem made : (move S o).Made (log S o) ⟨(), new⟩ new.parties :=
  ⟨⟨_, .inl rfl, subset_rfl⟩, rfl, by rintro _ ⟨⟩; rfl, subset_rfl, le_trans (by decide : 2 ≤ #({2, 3} : Finset (Fin 5)))
    (card_le_card fun x hx => mem_filter.2 ⟨by revert hx x; decide, fun _ => tk hc x (by simpa using hx)⟩)⟩
end Unerased
open Unerased in
theorem unerasedPasses : UnerasedPasses := by
  intro O RO S o K M s st sh J hc g l
  have st4 : K.Stands s (log S o) (move S o) [] 1 ⟨{4}, true⟩ :=
    stands_silent (by simp [move, Task.parties, Task.old, Task.new, new]) (.inr (.inr late))
  have ontime : ∀ c, c ≠ 4 → ¬ (move S o).Missed c := by
    rintro c h ⟨f, hf, e, k⟩
    simp [move, Record.frames] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h e.symm, k rfl, k rfl, k rfl, k rfl, h e.symm]
  have two : ∀ (P : Fin 5 → Prop), ¬ P 4 → ¬ (move S o).task.Has {} P := fun P n h => by
    have := (h.2 (new, new.parties) rfl).trans (card_le_of {2, 3} fun c hc q => by
      have : c ≠ 4 := fun e => n (e ▸ q)
      simp only [new, mem_insert, mem_singleton] at hc ⊢; tauto)
    revert this; decide
  refine ⟨?_, ⟨ontime 0 (by decide), ontime 1 (by decide)⟩, fun c => moved_away rfl (made hc) (by simp [old, new]), fun win hw => ?_⟩
  · rintro i run h ⟨x, o', n, e, k⟩
    simp [g, log] at e
    rcases e with e | e | e | e <;> simp [e.2.2.2.2] at k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lost fun _ q => (q.2.2.1 4 (by simp [move, Task.parties, Task.old, Task.new, new])).2 (.inl late)
  · exact lost fun _ q => two _ (fun r => r.2 (.inl late)) q.2.1
  · exact lost fun _ q => two _ (fun r => by
      simpa [Frame.Kept] using r.2 [held S] (by simp [move]) (by simp) (held S) (by simp) rfl) q.2.2.2
  · exact lost fun _ ⟨f, hf, n⟩ => n (by obtain rfl : f = ⟨{4}, true⟩ := by simpa [move] using hf
                                         exact st4)
  · exact lost fun _ q => q.2.2.2 _ (by simp [move]) st4
  · refine lost fun _ ⟨x, hx, no⟩ => no ⟨⟨(), new⟩, ?_⟩
    cases hx
    refine ⟨⟨made hc, fun c h rd => ⟨h, tk hc c ?_⟩⟩, le_trans (by decide : 2 ≤ #({2, 3} : Finset (Fin 5))) (card_le_card fun x hx =>
      mem_filter.2 ⟨by revert hx x; decide, clean hc x, .inl (tk hc x (by simpa using hx)), fun _ => ?_⟩)⟩
    · have : c ≠ 4 := fun e => rd.2 (.inl (e ▸ late))
      simp only [move, Task.new, Option.elim, new, mem_insert, mem_singleton] at h; tauto
    · rintro (m | ⟨_, q, hq, _⟩)
      exacts [ontime x (by rintro rfl; revert hx; decide) m, nomatch hq]
  · refine lost fun _ ⟨_, f, hf, _, e⟩ => ?_
    simp [move, Record.frames] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> cases e
  · exact (refusalsExcused _ _ _ S K M s g (move S o) []).2.2.1 {} 1 J
      (.inl ⟨(old, {0, 1}), rfl, 0, 0, new, (), o, [], by simp [g, log]⟩)

open Capped in
theorem spentElsewhereFails : SpentElsewhereFails := by
  unfold SpentElsewhereFails
  intro M
  refine pr_one _ _ ?_
  have p2 : (Nat.pair 0 0 = Nat.pair 1 0) = False := by simp [Nat.pair]
  have fits : asker.Fits 0 (.sign ⟨(), 1, univ, ()⟩ univ 0) [] () (Nat.pair 0 0, .inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 0, ()⟩)) :=
    ⟨by simp [Task.parties, Task.old, Task.new], by simp, by rintro _ ⟨⟩; exact ⟨⟨rfl, rfl, subset_rfl⟩, nofun⟩⟩
  have g1 : ∀ u, asker.guard 0 () [] (Move.step (S := scheme) () (Nat.pair 1 0) (.inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 7, ()⟩))) u =
      .ask (Move.step (S := scheme) () (Nat.pair 1 0) (.inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 7, ()⟩))) fun y => .ret (y, u) := fun u => by
    simp only [Coordinator.guard, Nat.unpair_pair]; rw [if_neg (by simp), if_pos (by simp)]; rfl
  show Leaves id (Prog.bind (Prog.serve M.answer (Prog.bind (Prog.bind (asker.guard 0 () [] _ _) _) _) _) _)
  rw [g1]
  simp only [Prog.bind, Prog.serve, Model.answer]
  rw [if_pos (by simp [M, Model.static, Log.Corrupt, Log.Started])]
  intro c
  have tl : (Task.sign (τ := types) ⟨(), 1, univ, ()⟩ univ 0).parties.toList = [()] := by
    rw [sign_parties, show (univ : Finset Unit) = {()} from rfl, toList_singleton]
  have h2 : asker.host spender () (.sign ⟨(), 1, univ, ()⟩ univ 0) []
      (Act.round (S := scheme) fun _ => some (Nat.pair 0 0, .inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 0, ()⟩))) ((), fun _ => none, []) =
      .ask (Move.step (S := scheme) () (Nat.pair 0 0) (.inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 0, ()⟩))) fun y =>
        .ret (fun _ => y.map (·.1), (), fun _ => if (y.map (·.1)).isSome then none else
          some ((Nat.pair 0 0, .inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 0, ()⟩)), some y),
          [[⟨(), (Nat.pair 0 0, .inl (.sign ⟨⟨(), 1, univ, ()⟩, univ, 0, ()⟩)), some y, y.map (·.1)⟩]]) := by
    simp only [Coordinator.host, List.flatten_nil, List.flatMap_nil, List.append_nil, Option.filter, fits, decide_true, if_true,
      Prog.serve, Coordinator.guard, Nat.unpair_pair, Option.elim, and_self, tl]
    show Prog.ask _ _ = _
    congr 1; funext y
    show Prog.ret _ = _
    simp [request]
  show Leaves id (Prog.bind (Prog.serve M.answer (Prog.bind (Prog.bind (asker.host spender () _ [] _ _) _) _) _) _)
  rw [h2]
  simp only [Prog.bind, Prog.serve, Model.answer]
  rw [if_pos (by simp [M, Model.static, Log.Corrupt, Log.Started, Log.add, p2])]
  intro c'
  refine won (K := asker) (P := fun w r l d => asker.Due w.pub r.task ∧ r.task.Has {} ∧ (∀ c ∈ r.task.parties, asker.Ready 0 w r l c) ∧ ¬ d)
    (d := False) (by simp [Coordinator.done]) ?_ ?_ ⟨⟨fun y hy => by cases hy; exact subset_rfl, nofun, trivial⟩, ⟨fun y hy => by cases hy; simp, nofun⟩,
      fun c _ => ⟨⟨by simp [Log.Clean, Log.Party, Log.Corrupt, Log.add], fun y hy _ => by cases hy; rfl, fun z => z.2⟩,
        on_time (by simp [Record.frames, Frame.Kept]) c⟩, id⟩
  · exact safe_of (C := ∅) (k := ⟨1, univ, ()⟩) (fun _ _ e => e) (by simp [Log.Corrupt, Log.add]) (.inr ⟨_, _, rfl, rfl⟩) (fun c _ => ⟨c, rfl⟩)
      (by simp [M, Model.static, Bad]) (by simp) (by simp [Log.Started, Log.add])
  · intro f hf _; left; simp [Record.frames] at hf; subst hf; simp [Frame.Kept]

end Common.Threshold.Rounds
