import MoulinHelped.Witness.PackedOnBytes.PassLapStep
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf namedOf)
variable (S : PkScript) {h : Bytes → Dig} (L : Low2 R5.Below S.g h) (parts : List Bytes)

def Passed (j : Sit) (l : Link Tri) : Prop :=
  l.party = j ∧ l.task = (tP S.key).afterCommit ∧ l.attempts = 0 ∧ l.n = 17 ∧ (∃ e, l.runBelow = .inr e) ∧ l.isOpen
structure MidL (pk : Sit → Bytes) (ro : List (ℕ × Bytes × Bytes)) (rc : List (Sit × Bytes × KeyInfo × (Sit → ℕ))) (K : ℕ)
    (P : Finset Sit) (lv : Sit → ℕ) (w : Wires Tri) (m : R5.Below) : Prop where
  wire : w.pk = pk ∧ w.committees = ro ∧ w.stored = rc
  links : ∀ j, ∃ l, w.links[cP j]? = some l ∧ (j ∈ P → Passed S j l) ∧ (j ∉ P → HoldsP S L parts j (lv j) l m)
  core : (L.core m).1.tables = [] ∧ (L.core m).2.runs.length = K + #P ∧ ∀ j ∉ P, S.RunAt (L.core m) j (lv j) (cP j)
  mates : ∀ i, ∃ l' ∈ w.links.find? (fun x => x.party = i ∧ S.ν i = x.nonce), l'.first = S.f i
variable {S L parts}
theorem MidP.toL {pk ro rc K lv w m} (M : MidP S L parts pk ro rc K lv w m) : MidL S L parts pk ro rc K ∅ lv w m :=
  ⟨M.wire, fun j => let ⟨l, hl, hh⟩ := M.links j; ⟨l, hl, fun e => absurd e (Finset.notMem_empty j), fun _ => hh⟩,
    ⟨M.core.1, by simpa using M.core.2.1, fun j _ => M.core.2.2 j⟩, M.mates⟩
theorem closes_after {l : Link Tri} (et : l.task = (tP S.key).afterCommit) (en : l.n = 17) (e0 : l.attempts = 0) : closes l = false := by
  simp [closes, Link.fields, e0, en, et, Task.afterCommit, Task.rounds, checkRounds]
theorem lock_step {T₁ : Table Tri} {rid₁ : Dig} {wd : Sit → MoulinMajority.Vals} {tab : Wit.Tab kit} (ok : S.Ok) (Lk : PkLock)
    (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L) (hrid : ridOf S.ν h parts = List.ofFn S.rid) (hν : ∀ i, (S.ν i).length = 64)
    {pk ro rc K P lv w m} (M : MidL S L parts pk ro rc K P lv w m) (j : Sit) (hjP : j ∉ P) (hj : j ∈ (tP S.key).holders)
    (h17 : lv j = 17) :
    ∃ y w' m', L.Makes (moveP S 17 j) (w, m) (some y) (w', m') ∧ MidL S L parts pk ro rc K (insert j P) lv w' m' := by
  obtain ⟨⟨e1, e2, e3⟩, lk, ⟨tb, kl, ra⟩, mt⟩ := M
  obtain ⟨l, hl, -, hh⟩ := lk j
  obtain ⟨W, ea, ef, elast, eo, es, ens, enr⟩ := hh hjP
  rw [h17] at W elast eo enr
  have op : l.isOpen := by rw [eo]; simp [hj]
  obtain ⟨y, w', s', said, l₂, mk, kp, q, p1, p2, p3, s2, f2, sd2, ns2, pass, nopass, sent, runs, rc2, -⟩ :=
    pk_replies R5.Below S.g h L w m S.key S.B S.X S.given S.ν (fun _ _ => []) parts S.f (cP j) j 17 l
      (fun said z' => (∃ b, said = .sent b) ∧ z'.1.tables = [] ∧ R5.OnBytes.Frame (.inl (cP j)) (L.core m) z' ∧
        z'.2.runs.length = (L.core m).2.runs.length + 1 ∧ z'.2.stored = (L.core m).2.stored)
      (by norm_num) hν hl W op elast (fun e => absurd e (by norm_num)) (fun l' s₁ W' ea' es' cs _ => by
        have ra₁ := ra j hjP; rw [h17] at ra₁
        obtain ⟨z', b, sup, t', fr, rl, rr⟩ := Lk S ok (L.core s₁) j (cP j) hj (cs ▸ tb) (cs ▸ ra₁)
        have hr : heardP (tP S.key) (at' (tP S.key) 17) (S.B 17) S.ν (S.X 17) (ridOf S.ν h parts) (if 17 = 0 then some S.f else none) =
            S.got 17 := by rw [hrid]; rfl
        obtain ⟨m', act, cm, kp'⟩ := mach.2.2.2.2.2.2.1 l' (S.got 17) (S.mine 17 j) s₁ (cP j) _ _ (ea'.trans ea)
          ⟨S.key, ⟨4, 2, 3, {1, 2, 3}⟩, W'.2.1, by decide⟩ ((W'.2.2.2.2.2.2.2 (by omega)).1.trans hrid)
          (fun e => by rw [W'.2.2.2.1] at e; omega) (by
            rw [W'.2.2.2.1, if_neg (by omega), if_neg (by omega)]; exact sup)
        refine ⟨_, m', by rw [hr]; exact act, kp', ?_⟩
        rw [cm]; exact ⟨⟨b, rfl⟩, t', cs ▸ fr, cs ▸ rl, cs ▸ rr⟩)
  obtain ⟨⟨b, hs⟩, t', fr, rl, rr⟩ := q
  have ps : (L.core m).2.runs.length < (L.core s').2.runs.length := by rw [rl]; exact Nat.lt_succ_self _
  obtain ⟨a1, a2, a3, a4⟩ := pass ps
  obtain ⟨la, lo⟩ := sent b hs
  refine ⟨y, w', s', mk, ⟨⟨p1.trans e1, p2.trans e2, ?_⟩, fun i => ?_, ⟨t', ?_, fun i hi => ?_⟩, fun i => ?_⟩⟩
  · rw [rc2, if_neg (by rw [rr]; exact lt_irrefl _), List.nil_append, e3]
  · by_cases e : i = j
    · subst e
      refine ⟨l₂, by rw [p3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1,
        fun _ => ⟨s2, a1, a3, a2, ⟨_, a4⟩, by rw [lo, closes_after a1 a2 a3]; rfl⟩, fun u => absurd (mem_insert_self _ _) u⟩
    · obtain ⟨x, hx, hp, hh'⟩ := lk i
      refine ⟨x, by rw [p3, List.getElem?_set_ne (cP_inj.ne (Ne.symm e))]; exact hx, fun u => hp ((mem_insert.1 u).resolve_left e),
        fun u => (hh' (fun v => u (mem_insert_of_mem v))).mono kp.2⟩
  · rw [rl, kl, card_insert_of_notMem hjP]; omega
  · have e : i ≠ j := fun e => hi (e ▸ mem_insert_self _ _)
    obtain ⟨h1, x, hx, rest⟩ := ra i (fun u => hi (mem_insert_of_mem u))
    exact ⟨h1, x, by rw [fr.1 (cP i) (by simpa using cP_inj.ne (Ne.symm e))]; exact hx, rest⟩
  · obtain ⟨a, ha, af⟩ := mt i
    obtain ⟨a', ha', af'⟩ := find_set (p := fun z => z.1 = i ∧ S.ν i = z.2) hl (s2.trans W.1.symm) ns2 f2 (a := a) (by simpa using ha)
    exact ⟨a', by rw [p3]; simpa using ha', af'.trans af⟩
end MoulinHelped.ByteMove.PkWit.Pass
