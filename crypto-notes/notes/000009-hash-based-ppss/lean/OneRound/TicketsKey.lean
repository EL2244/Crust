import OneRound.FalseKey
import OneRound.Tickets

/-! The two-round protocol: honest clients return only the key or `⊥`. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Tickets

open Scheme.Game

variable {X : Type} {Y : X → Type} {Server W V Key : Type} [Fintype Server] [AddCommGroup V] {T L B : ℕ}

def hpt : Call X Server W V Key T L → Option (V × W)
  | .h₂ p => some p
  | _ => none

/-- The point of line 5. -/
noncomputable def cpt : Client Server W V T L → (Server → Option (Rep V L)) → Option (V × W)
  | .asked a tried, replies =>
    if ∃ k ∈ a.z.1.1, (replies k).bind Sum.getRight? = none then none
    else some (a.c - ∑ k ∈ a.z.1.1, ((replies k).bind Sum.getRight?).getD 0, tried)
  | _, _ => none

/-- Clients hold the check value `C`, and wait for answers from the servers of their ticket. -/
def Link (M : Finset Server) (C : V) : Option (Client Server W V T L) → (Server → Option (Req Server V T L)) → Prop
  | some (.again _ _ first), _ => ∀ k ∉ M, ∀ p, first k = some p → p.C = C
  | some (.asked a _), sent => a.C = C ∧ ∃ d, sent = fun k => if k ∈ a.z.1.1 then some (.digest a.z d) else none
  | some (.failed a), _ => a.C = C
  | _, _ => True

variable (o : Oracle (Value Y Server W V Key T L))

/-- The test of line 5. -/
noncomputable def finish (a : Agreed Server W V T L) (v : V × V) : Step Server W V T L :=
  if v.1 = a.C then (.done, fun _ => none, some (some v.2)) else (.failed a, fun _ => none, some none)

theorem run_asked (a tried pw replies) : (next (.asked a tried) pw replies).run o =
    (cpt (.asked a tried) replies).elim stop fun y => finish a (o (.h₂ y)) := by
  simp only [next, cpt]
  split_ifs
  exacts [rfl, Alg.run_bind _ _ _]

omit [Fintype Server] [AddCommGroup V] in
theorem serve_C {k st a b req p} (h : ((serve B k st a b req).run o).1 = some (.inl p)) : p.C = st.C := by
  cases req with
  | salt S j =>
    simp only [serve] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split_ifs at h
        · simp at h
        · simp only [Alg.run_bind', Alg.run_pure, Option.some.injEq, Sum.inl.injEq] at h
          rw [← h]
  | digest z d =>
    simp only [serve] at h
    split_ifs at h <;> simp at h

variable {M : Finset Server} {C : V}

omit [Fintype Server] [AddCommGroup V] in
theorem link_digest {a : Agreed Server W V T L} (ha : a.C = C) (pw : W) :
    Link M C (some ((digest a pw).run o).1) ((digest a pw).run o).2.1 ∧ ((digest a pw).run o).2.2 = none := by
  unfold digest
  split_ifs
  · exact ⟨ha, rfl⟩
  · simp only [Alg.run_bind', Alg.run_pure]
    exact ⟨⟨ha, _, rfl⟩, trivial⟩

omit [Fintype Server] [AddCommGroup V] in
theorem link_agree (hM : #M < T) {S : Sets Server T} {parts : Server → Option (Part V L)}
    (h : ∀ k ∉ M, ∀ p, parts k = some p → p.C = C) (pw : W) :
    Link M C (some ((agree S parts pw).run o).1) ((agree S parts pw).run o).2.1 ∧
      ∀ k, ((agree S parts pw).run o).2.2 ≠ some (some k) := by
  unfold agree
  split_ifs with e
  · obtain ⟨k, hk, hk'⟩ := exists_mem_notMem_of_card_lt_card (hM.trans_eq S.2.symm)
    obtain ⟨p, hp, t⟩ := e.choose_spec k hk
    have := link_digest o (M := M) (a := ⟨(S, e.choose.1), fun k => if k ∈ S.1 then (parts k).map (·.u) else none,
      e.choose.2.1, e.choose.2.2, []⟩) (C := C) (by rw [← t]; exact h k hk' p hp) pw
    exact ⟨this.1, by simp [this.2]⟩
  · simp [stop, Link]

theorem link_next (hM : #M < T) {now : Client Server W V T L} {sent} {replies : Server → Option (Rep V L)} (pw : W)
    (link : Link M C (some now) sent) (h : ∀ k ∉ M, ∀ p, replies k = some (.inl p) → p.C = C) :
    Link M C (some ((next now pw replies).run o).1) ((next now pw replies).run o).2.1 ∧
      ∀ k, ((next now pw replies).run o).2.2 = some (some k) → ∃ y, cpt now replies = some y ∧ o (.h₂ y) = (C, k) := by
  have parts : ∀ k ∉ M, ∀ p, (replies k).bind Sum.getLeft? = some p → p.C = C := fun k hk p e => by
    obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e
    exact h k hk p (by rw [hr, Sum.getLeft?_eq_some_iff.1 e])
  cases now with
  | fresh S => simp [next, Link]
  | opened S =>
    simp only [next]
    split_ifs
    · simp [stop, Link]
    · exact (link_agree o hM parts pw).imp_right fun h k e => (h k e).elim
    · split
      · simp [stop, Link]
      · exact ⟨parts, by simp⟩
  | again S j first =>
    refine (link_agree o hM (fun k hk p e => ?_) pw).imp_right fun h k e => (h k e).elim
    split_ifs at e
    exacts [link k hk p e, parts k hk p e]
  | asked a tried =>
    rw [run_asked]
    cases cpt (.asked a tried) replies with
    | none => simp [stop, Link]
    | some y =>
      simp only [Option.elim, finish]
      split_ifs with e
      · exact ⟨trivial, fun k hk => ⟨_, rfl, Prod.ext (e.trans link.1) (by simpa using hk)⟩⟩
      · exact ⟨link.1, by simp⟩
  | failed a => exact (link_digest o link pw).imp_right fun h k e => by simp [next, h] at e
  | done => simp [next, Link]

theorem next_congr {o o' : Oracle (Value Y Server W V Key T L)} (e₁ : ∀ p, o' (.h₁ p) = o (.h₁ p)) (now pw replies)
    (e₂ : ∀ p, cpt now replies = some p → o' (.h₂ p) = o (.h₂ p)) :
    (next now pw replies).run o' = (next now pw replies).run o := by
  have dig (a pw) : (digest a pw).run o' = (digest a pw).run o := by simp [digest, Alg.run_ite, h₁, e₁]
  have agr (S parts pw) : (agree S parts pw).run o' = (agree S parts pw).run o := by
    unfold agree; split_ifs; exacts [dig _ _, rfl]
  cases now with
  | opened S => simp only [next]; split_ifs; exacts [rfl, agr _ _ _, by split <;> rfl]
  | again => exact agr _ _ _
  | asked a tried =>
    rw [run_asked, run_asked]
    cases e : cpt (.asked a tried) replies with
    | none => rfl
    | some y => simp only [Option.elim, e₂ y e]
  | failed => exact dig _ _
  | _ => rfl

variable [Fintype X] [∀ x, Fintype (Y x)] {Cl D I : Type} [Fintype Cl] [Fintype D] [Fintype W] [Fintype V] [Fintype Key]
  [Nonempty Key] {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W} {typed : I → D → W} {qS qH qU : ℕ}

theorem Pr_wrong (hM : #M < T) (A : (game B F M Cl word typed).Adversary) (hA : Within A qS qH qU) (real : Bool) :
    Pr (fun ω => (result A real ω).2.wrong) ≤ (qH + qU) / Fintype.card V := by
  refine Pr_le_of_slices (A := (Oracle Y × (Salted Server W V T L → V)) × (game B F M Cl word typed).Draw)
    (B := V × W → V × V) ⟨fun x => ((x.1.1.1, x.1.1.2, x.2), x.1.2), fun ω => (((ω.1.1, ω.1.2.1), ω.2), ω.1.2.2),
      fun _ => rfl, fun _ => rfl⟩ (by positivity) fun ⟨⟨O, H₁⟩, d⟩ => ?_
  let y₀ : V × W := (d.2.2.1.1, word d.1)
  let o (h : V × W → V × V) := oracle F (O, H₁, h)
  have set (h h') (e : h' y₀ = h y₀) : (setup (word d.1) d.2.2.1).run (o h') = (setup (word d.1) d.2.2.1).run (o h) := by
    simp only [setup, Alg.run_bind', Alg.run_each, Alg.run_ite, Alg.run_map, Alg.run_pure, h₁, h₂, prf, Alg.run_query, o,
      oracle]
    rw [e]
  have val (h) : ((setup (word d.1) d.2.2.1).run (o h)).1 = (h y₀).2 ∧
      ∀ k, (((setup (word d.1) d.2.2.1).run (o h)).2 k).C = (h y₀).1 := by
    simp only [setup, Alg.run_bind', Alg.run_pure, h₂, Alg.run_query, o, oracle]
    exact ⟨rfl, fun _ => rfl⟩
  let H (h) : (game B F M Cl word typed).Plain := honest (o h) real d
  have from_C (h c sent replies) (hf : (H h).From c sent replies) :
      ∀ k ∉ M, ∀ p, replies k = some (.inl p) → p.C = (h y₀).1 := fun k hk p e => by
    obtain ⟨req, a, b, -, e⟩ := hf k _ hk e
    exact (serve_C _ e).trans ((val h).2 k)
  have start (C : V) (S : Sets Server T) (sent) (_ : Link (W := W) (L := L) M C none sent) : Link (W := W) M C (some (.fresh S)) sent := trivial
  refine le_trans (Pr_mono fun h w => ?_) (Pr_col (qS := qS) (hpt := hpt) (cpt := cpt) y₀
    (fun v => A.at (o fun _ => v) real d) H (fun h _ => Link M (h y₀).1) (fun _ _ => trivial) (fun _ _ => start _)
    (fun h c m now sent replies link hf => (link_next _ hM _ link (from_C h c _ _ hf)).1) ?_ ?_ ?_ ?_ ?_)
  · have same : A.at (o fun _ => h y₀) real d = A.at (o h) real d := by
      unfold Adversary.at; exact congrArg (fun t : V × (Server → Stored Server V Key T L) => A (if real then t.1 else d.2.1) fun k => t.2 k) (set _ _ rfl)
    by_contra never
    rw [same] at never
    rw [result_eq hA] at w
    refine not_wrong (Link := fun _ => Link M (h y₀).1) (fun _ => trivial) (fun _ => start _)
      (fun c m now sent replies link hf => (link_next _ hM _ link (from_C h c _ _ hf)).1)
      (fun c m now sent replies k link hf e ne => ?_) _ never w
    obtain ⟨y, hy, e⟩ := (link_next _ hM _ link (from_C h c _ _ hf)).2 k e
    have e : h y = ((h y₀).1, k) := e
    refine ⟨y, hy, fun e' => ne ?_, by rw [e]⟩
    rw [e'] at e
    exact (congrArg Prod.snd e).symm.trans (val h).1.symm
  · rintro h h' (y | y | y | y) e
    exacts [rfl, rfl, e y rfl, rfl]
  · intro h h' e
    refine ⟨?_, congrArg Prod.fst (set h h' e), rfl⟩
    funext k n a b req
    change (serve B k (((setup (word d.1) d.2.2.1).run (o h')).2 k) a b req).run (o h') =
      (serve B k (((setup (word d.1) d.2.2.1).run (o h)).2 k) a b req).run (o h)
    rw [set h h' e]
    cases req with
    | salt S j =>
      simp only [serve]
      split
      · rfl
      · split
        · rfl
        · simp [Alg.run_ite, prf, o, oracle]
    | digest z d => simp [serve, Alg.run_ite, prf, o, oracle]
  · exact fun h h' c m now r e => next_congr (o := o h) (o' := o h') (fun _ => rfl) _ _ _ e
  · rintro (y | y | y | y) e <;> simp [hpt] at e ⊢
  · intro h s c now link e
    cases now with
    | asked a tried =>
      obtain ⟨-, d, sent⟩ := link
      have all : ∀ k ∈ a.z.1.1, (s.replies c k).bind Sum.getRight? ≠ none := by simpa [cpt] using e
      obtain ⟨k, hk⟩ := card_pos.1 (show 0 < #a.z.1.1 by rw [a.z.1.2]; omega)
      refine ⟨⟨k, .digest a.z d, by simp [sent, hk], trivial⟩, fun k hk e => all k (by simpa [sent] using hk) ?_⟩
      simp [Run.replies, e]
    | _ => simp [cpt] at e

end OneRound.Tickets
