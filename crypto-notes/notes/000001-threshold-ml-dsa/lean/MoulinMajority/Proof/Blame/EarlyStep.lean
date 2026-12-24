import MoulinMajority.Proof.Blame.Gather
import MoulinMajority.Proof.Packed.NameEarlyRun
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {m m' : CoordRuns G} {w : World G} {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {j : Party G}

theorem Waits.frame {c : ℕ} (h₀ : Waits t h c j m w) {x : Move G} {y : x.Reply × World G} (hx : Moves Task.plan w x y)
    (h1 : ∀ r p, x ≠ .reply c r p) (h2 : x ≠ .abort c) (le : m.prep ⊆ m'.prep) : Waits t h c j m' y.2 := by
  obtain ⟨hc, a, ha, h'⟩ := h₀
  exact ⟨le hc, a, ((move_frame hx).2 c (List.getElem?_eq_some_iff.1 ha).1 h1 h2).trans ha, h'⟩
theorem tied_inj (tied : Tied t h c m w) {i j} (hi : i ∈ t.parties \ G.corrupt) (hj : j ∈ t.parties \ G.corrupt) (e : c i = c j) : i = j := by
  obtain ⟨-, a, ha, rfl, -⟩ := tied.runs i hi
  obtain ⟨-, b, hb, rfl, -⟩ := tied.runs j hj
  rw [e, hb] at ha
  cases ha; rfl
theorem le_grown (m : CoordRuns G) (l l' : List ℕ) : m.Le { m with prep := m.prep ++ l, online := m.online ++ l' } :=
  ⟨List.subset_append_left _ _, List.subset_append_left _ _, Subset.refl _⟩
def Flown (t : Task G) (l : List ((Party G → Message G) × View G)) (c : ℕ) (j : Party G) (x : Response G) (m : CoordRuns G) (w : World G) : Prop :=
  ∃ b, x = .sent b ∧ ∀ (h' : RoundLog G) B v, h'.rounds = l ++ [(B, v)] → B j = b → Waits t h' c j m w
theorem sent_due {b : Message G} : Sends (.sent b : Response G) ∧ (.sent b : Response G) ≠ .quiet ∧ ∀ i, (.sent b : Response G) ≠ .complaint i :=
  ⟨rfl, nofun, nofun⟩

theorem startStep' : StartStep := fun G U μ t m z hG hρ hb hz => by
  refine (Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun j y m z => y.1 = .quiet ∨ Flown t [] y.2.1 j y.1 m z.1)
    (fun j hj m z _ _ => Gives.visit fun z₁ n e => Gives.move fun r hr z₃ n' e' => ?_)
    (fun m m' z z' hf le _ => ⟨trivial, fun j _ y => Or.imp_right fun ⟨b, e, h⟩ =>
      ⟨b, e, fun h' B v h1 h2 => (h h' B v h1 h2).free hG hρ hf le⟩⟩) trivial fun _ _ => trivial).mono ?_
  · have mv := moves_of hG hρ hr
    rw [e] at mv
    refine ⟨le_grown .., trivial, ?_, fun j' _ _ => ⟨id, fun y => Or.imp_right fun ⟨b, e₁, h⟩ => ⟨b, e₁, fun h' B v h1 h2 => ?_⟩⟩⟩
    · rcases start_cases mv with ⟨-, hy⟩ | hy
      · obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
        dsimp only at y1 y2
        refine .inr ⟨{}, y1, fun h' B v h1 h2 => ⟨?_, _, by rw [e', y2]; exact List.getElem?_concat_length, rfl, ?_, rfl, ?_, ?_, ?_⟩⟩
        · simp [y2, World.begun]
        all_goals simp [RoundLog.digest, h1, h2]
      · exact .inl (congrArg Prod.fst hy)
    · rw [e']; exact (h h' B v h1 h2).frame mv nofun nofun (List.subset_append_left _ _)
  · rintro y m' z' ⟨le, -, said, hd, hp⟩
    refine ⟨le, taken_holds hd fun j hj => ?_, fun hn h v e f nn => ⟨by simp [e], Tied.formed_concat (h := {}) (fun n x hx => by simp at hx) (by simp [e]) f, by simpa [e] using nn,
      fun j hj => ?_⟩⟩
    · rcases hp j hj with e | ⟨b, e, -⟩
      · exact .inl ⟨rfl, e⟩
      · exact .inr (.inr (by rw [show said j = _ from e]; exact sent_due))
    · obtain ⟨h1, h2, -⟩ := taken_none hd hn hj
      obtain ⟨b, e₁, h3⟩ := (hp j hj).resolve_left h2
      exact h3 h _ v e (by rw [bodies, h1, show said j = _ from e₁]; rfl)

theorem Waits.flown {l y a s k v} {w₁ : World G} (e : h.rounds = l ++ [y]) (formed : Formed t { h with rounds := l } y) (hb : t.Batch) {c : ℕ}
    (h₀ : Waits t h c j m w) (ha : w.runs[c]? = some a) (e₁ : w₁.runs = w.runs) :
    Flown t h.rounds c j (.sent (s.body (w₁.own (heard a y.2.broadcast (y.2.priv j) v)))) m (w₁.flown c (heard a y.2.broadcast (y.2.priv j) v) s k) := by
  obtain ⟨hc, a', ha', rfl, hd, -, hl, h1, h2⟩ := h₀
  cases ha.symm.trans ha'
  have len : a.transcript.past.length = l.length := by rw [hd, (digest_gots e).2.1]
  refine ⟨_, rfl, fun h' B v' e' hB => ⟨hc, _, List.getElem?_set_self (e₁ ▸ (List.getElem?_eq_some_iff.1 ha).1), rfl, ?_, rfl, ?_,
    fun x hx _ => ?_, ?_⟩⟩
  · simp [heard, hd, RoundLog.digest, e', e]
  · simp [heard, hl, e', hB]
  · rw [e', List.getElem?_append_left (by simp [e])] at hx
    simp only [heard, len]
    split_ifs with h0
    · obtain ⟨act, -, f⟩ := formed.parts
      obtain ⟨-, S, key, K, rfl⟩ := hb
      rw [List.length_eq_zero_iff.1 h0] at e
      cases (show some y = some x by simpa [e] using hx)
      funext i
      rw [(f a.party).1]
      simp [hd, RoundLog.digest, Task.receivers, formReply]
    · exact h1 x hx (by simp [e]; omega)
  · simp only [heard, hd, h2, e', e, List.dropLast_concat, List.zipIdx_append, List.foldl_append]
    simp [RoundLog.digest, e]

theorem replyStep' : ReplyStep := fun G U μ t m z hG hρ hb hz h c i tied ⟨s, k, hs⟩ => by
  by_cases hpk : t.slots = 0
  swap
  · have ok : Ok t := ⟨hG, hb.1, hpk⟩
    obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
    have hgots : h.gots = heardOf (h.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
    obtain ⟨lt, go, -⟩ := Call.stage_fly stages ok (hgots ▸ hs)
    rw [(digest_gots (t := t) e).2.2.2]
    refine (Gives.gather (fun _ z => z.1.Sane Task.plan ∧ ∀ j₀, TagsStand t h y c (sentAt t (h.digest t).reply j₀ (l.length + 1)).echo z.1)
      (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Blames t j x.1 ∨ Flown t h.rounds (c j) j x.1 m z.1)
      (fun j hj m z hI hP => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
      (fun m m' z z' hf le hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, fun j₀ => (hI.2 j₀).grows (free_grows hG hρ hf hI.1)⟩,
        fun j _ y => Or.imp_right fun ⟨b, e, h⟩ => ⟨b, e, fun h' B v h1 h2 => (h h' B v h1 h2).free hG hρ hf le⟩⟩)
      ⟨hz, fun j₀ => Name.tied_ready ok hz e tied j₀⟩ tied.runs).mono ?_
    · have mv := moves_of hG hρ hr
      rw [← e₁] at hI hP
      have ne {j'} (hj' : j' ∈ t.parties \ G.corrupt) (n : j' ≠ j) (r p) : Move.reply (c j) y.2.broadcast (y.2.priv j) ≠ .reply (c j') r p :=
        fun e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)
      rw [e₃, ← e₁]
      refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, fun j₀ => (hI.2 j₀).grows (grows_step hG hρ hI.1 hr)⟩, ?_,
        fun j' hj' n => ⟨fun h => h.frame mv (ne hj' n) nofun (List.subset_append_left _ _), fun y => Or.imp_right fun ⟨b, e₁, h⟩ =>
          ⟨b, e₁, fun h' B v h1 h2 => (h h' B v h1 h2).frame mv (ne hj' n) nofun (List.subset_append_left _ _)⟩⟩⟩
      obtain ⟨-, a, ha, -⟩ := id hP
      have fy : Formed t { h with rounds := l } y := (tied.formed l.length y (by simp [e])).congr (by simp [e])
      rcases Name.hears_tied ok hI.1 hb e fy (fun h0 => tied.nonces y (by simp [e, h0])) hj hP (hI.2 j) with h' | ⟨i, hi, h'⟩
      · obtain ⟨s', k', hk'⟩ : ∃ s' k', (t.plan.party t j).after h.gots = .send s' k' := by
          rw [hgots]
          rcases Call.stage_cases stages ok t.plan j (h.rounds.map (·.2.broadcast)) with ⟨-, -, k', c'⟩ | ⟨b', -⟩ | ⟨b', -⟩
          · exact ⟨_, k', c'⟩
          · omega
          · exact (b' (by rw [min_eq_left (by omega)]; exact go)).elim
        obtain ⟨μ', w₁, v, h1, -, -, -, -, hy⟩ := reply_goes mv ha (hk' ▸ h')
        obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
        dsimp only at y1 y2
        rw [y1, y2]
        exact .inr (Waits.flown e fy hb ⟨List.subset_append_left _ _ hP.1, hP.2⟩ ha h1)
      · obtain ⟨μ', hy⟩ := mv
        exact .inl ⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩
    · rintro y m' z' ⟨le, -, said, hd, hp⟩
      refine ⟨le, taken_holds hd fun j hj => .inr ((hp j hj).imp_right fun ⟨b, e, _⟩ => by
        rw [show said j = _ from e]; exact sent_due), fun hn h' v e' f => ⟨by simp [e'],
        Tied.formed_concat tied.formed e' f, fun x hx => tied.nonces x ?_, fun j hj => ?_⟩⟩
      · rwa [e', List.getElem?_append_left (by simp [e])] at hx
      · obtain ⟨h1, -, h2, -⟩ := taken_none hd hn hj
        obtain ⟨b, e₁, h3⟩ := (hp j hj).resolve_left h2
        exact h3 h' _ v e' (by rw [bodies, h1, show said j = _ from e₁]; rfl)
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run hpk hz e
  obtain ⟨σ', hσ', -⟩ := (member_fly hpk).1 ⟨k, hs⟩
  rw [(digest_gots (t := t) e).2.2.2]
  refine (Gives.gather (fun _ z => z.1.Sane Task.plan ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Blames t j x.1 ∨ Flown t h.rounds (c j) j x.1 m z.1)
    (fun j hj m z hI hP => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m m' z z' hf le hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, hI.2.grows (free_grows hG hρ hf hI.1)⟩, fun j _ y =>
      Or.imp_right fun ⟨b, e, h⟩ => ⟨b, e, fun h' B v h1 h2 => (h h' B v h1 h2).free hG hρ hf le⟩⟩)
    ⟨hz, tied_ready hpk hz e tied hσ i⟩ tied.runs).mono ?_
  · have mv := moves_of hG hρ hr
    rw [← e₁] at hI hP
    have ne {j'} (hj' : j' ∈ t.parties \ G.corrupt) (n : j' ≠ j) (r p) : Move.reply (c j) y.2.broadcast (y.2.priv j) ≠ .reply (c j') r p :=
      fun e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)
    rw [e₃, ← e₁]
    refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, hI.2.grows (grows_step hG hρ hI.1 hr)⟩, ?_, fun j' hj' n =>
      ⟨fun h => h.frame mv (ne hj' n) nofun (List.subset_append_left _ _), fun y => Or.imp_right fun ⟨b, e₁, h⟩ =>
        ⟨b, e₁, fun h' B v h1 h2 => (h h' B v h1 h2).frame mv (ne hj' n) nofun (List.subset_append_left _ _)⟩⟩⟩
    obtain ⟨-, a, ha, -⟩ := id hP
    have fy : Formed t { h with rounds := l } y := (tied.formed l.length y (by simp [e])).congr (by simp [e])
    rcases hears_tied hpk hI.1 hb e fy (fun h0 => tied.nonces y (by simp [e, h0])) hj hP hσ
      (by rw [(sentAt_echo i _ σ).1]; exact hI.2) with h' | ⟨i, hi, h'⟩
    · obtain ⟨k', hk'⟩ := (member_fly (i := j) hpk).2 ⟨σ', hσ', rfl⟩
      obtain ⟨μ', w₁, v, h1, -, -, -, -, hy⟩ := reply_goes mv ha (hk' ▸ h')
      obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
      dsimp only at y1 y2
      rw [y1, y2]
      exact .inr (Waits.flown e fy hb ⟨List.subset_append_left _ _ hP.1, hP.2⟩ ha h1)
    · obtain ⟨μ', hy⟩ := mv
      exact .inl ⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩
  · rintro y m' z' ⟨le, -, said, hd, hp⟩
    refine ⟨le, taken_holds hd fun j hj => .inr ((hp j hj).imp_right fun ⟨b, e, _⟩ => by
      rw [show said j = _ from e]; exact sent_due), fun hn h' v e' f => ⟨by simp [e'],
      Tied.formed_concat tied.formed e' f, fun x hx => tied.nonces x ?_, fun j hj => ?_⟩⟩
    · rwa [e', List.getElem?_append_left (by simp [e])] at hx
    · obtain ⟨h1, -, h2, -⟩ := taken_none hd hn hj
      obtain ⟨b, e₁, h3⟩ := (hp j hj).resolve_left h2
      exact h3 h' _ v e' (by rw [bodies, h1, show said j = _ from e₁]; rfl)

theorem table_lookup_suffix {l l' : List (SessionId G × Table G)} (s : l <:+ l') (n : (l'.map (·.1)).Nodup) {I} (hI : (l.lookup I).isSome) :
    l'.lookup I = l.lookup I := by
  obtain ⟨k, rfl⟩ := s
  induction k with
  | nil => rfl
  | cons x k ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at n
    have : (I == x.1) = false := beq_eq_false_iff_ne.2 fun e => n.1 (by
      rw [← e, List.map_append]; exact List.mem_append_right _ (lookup_isSome_iff.1 hI))
    rw [List.cons_append, ← ih n.2]
    simp only [List.lookup, this]
theorem own_of_grows {ρ : Task G → Plan} {w' : World G} (hw : w.Tidy ρ) (hw' : w'.Tidy ρ) (g : w.Grows w') {c : ℕ} {a : PrepRun G}
    (ha : w.runs[c]? = some a) : w'.own a = w.own a := by
  simp only [World.own]
  rcases e : a.transcript.sid with _ | I
  · rfl
  · obtain ⟨J, e', hJ⟩ := World.index_isSome_iff.1 ((hw.runs c a ha).mate (Transcript.rid_isSome.1 (by rw [e]; rfl))).2
    cases e.symm.trans e'
    simp only [Option.bind_some, table_lookup_suffix g.tables hw'.tables hJ]

theorem showStep' : ShowStep := fun G U μ t m z₀ hG hρ hb hz h c tied two open' few => by
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  refine (Gives.gather (fun _ z => z.1.Sane Task.plan ∧ z₀.1.Grows z.1) (fun j _ z => z.1.runs[c j]? = z₀.1.runs[c j]?)
    (fun j x _ _ => ∃ a ∈ z₀.1.runs[c j]?, x.1 = .disclosed (z₀.1.own a).streams a.own.2)
    (fun j hj m z hI hP => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m m' z z' hf _ hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, hI.2.trans (free_grows hG hρ hf hI.1)⟩, fun _ _ _ => id⟩)
    ⟨hz, .refl _⟩ fun _ _ => rfl).mono fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, said, hd, hp⟩
  have mv := moves_of hG hρ hr
  rw [← e₁] at hI hP
  rw [e₃, ← e₁]
  refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, hI.2.trans (grows_step hG hρ hI.1 hr)⟩, ?_, fun j' hj' n =>
    ⟨fun h => ?_, fun _ => id⟩⟩
  · by_cases hpk : t.slots = 0
    · obtain ⟨a, σ, k, ha, -, hd, hσ, hk, -, hl, -⟩ := (tied.runs j hj).run hpk hz e
      obtain ⟨μ', hy⟩ := mv
      rw [answer_stop, hP, ha] at hy
      refine ⟨a, ha, (congrArg Prod.fst hy).symm.trans ?_⟩
      rw [← own_of_grows hz.toTidy hI.1.toTidy hI.2 ha]
      refine if_pos ⟨by rw [hk]; rfl, by rw [hd]; exact hb.tries, fun h0 => ?_, fun x hx hs => ?_⟩
      · have := (digest_gots (t := t) e).2.1
        rw [← hd, h0] at this
        simp [e, ← this] at two
      · cases hl.symm.trans hx
        obtain ⟨echo, κ, rfl⟩ := Plan.sentAt_lock hs
        exact open' hpk echo κ hσ
    · obtain ⟨a, k, ha, -, hd, -, -, hk, -, hl, -⟩ := Name.waits_run ⟨hG, hb.1, hpk⟩ hz e (tied.runs j hj)
      obtain ⟨μ', hy⟩ := mv
      rw [answer_stop, hP, ha] at hy
      refine ⟨a, ha, (congrArg Prod.fst hy).symm.trans ?_⟩
      rw [← own_of_grows hz.toTidy hI.1.toTidy hI.2 ha]
      refine if_pos ⟨by rw [hk]; rfl, by rw [hd]; exact hb.tries, fun h0 => ?_, fun x hx hs => ?_⟩
      · have := (digest_gots (t := t) e).2.1
        rw [← hd, h0] at this
        simp [e, ← this] at two
      · cases hl.symm.trans hx
        have := few hpk
        rw [e, List.length_append, List.length_singleton] at this
        rw [sentAt_step, if_neg (by omega)] at hs
        simp at hs
  · obtain ⟨-, a, ha, -⟩ := tied.runs j' hj'
    rw [← h]
    exact (move_frame mv).2 _ (List.getElem?_eq_some_iff.1 (h.trans ha)).1 nofun
      fun e => n (tied_inj tied hj' hj (Move.abort.inj e).symm)
end MoulinMajority
