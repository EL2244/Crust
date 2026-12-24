import MoulinHelped.Witness.PackedOnBytes.PassLapDefs
import MoulinHelped.Witness.PackedOnBytes.PassWalkReply
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf namedOf)
variable {S : PkScript} {h : Bytes → Dig} {L : Low2 R5.Below S.g h} {parts : List Bytes}

theorem HoldsP.mono {j n l} {m m' : R5.Below} (u : HoldsP S L parts j n l m) (v : L.named m ≤ L.named m') : HoldsP S L parts j n l m' :=
  ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun x hx => v _ (u.2.2.2.2.2.2.1 x hx),
    fun h1 i hi => v _ (u.2.2.2.2.2.2.2 h1 i hi)⟩
theorem find_set {p : Sit × Bytes → Prop} [DecidablePred p] {L' : List (Link Tri)} {c : ℕ} {l l₂ : Link Tri} (hl : L'[c]? = some l)
    (e1 : l₂.party = l.party) (e2 : l₂.nonce = l.nonce) (e3 : l₂.first = l.first) {a : Link Tri}
    (ha : L'.find? (fun x => p (x.party, x.nonce)) = some a) :
    ∃ a' ∈ (L'.set c l₂).find? (fun x => p (x.party, x.nonce)), a'.first = a.first := by
  induction L' generalizing c with
  | nil => simp at ha
  | cons x L' ih =>
    rcases c with _ | c
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      by_cases hx : p (x.party, x.nonce)
      · rw [List.find?_cons_of_pos (by simpa using hx)] at ha
        cases ha
        refine ⟨l₂, ?_, e3⟩
        rw [List.set_cons_zero, List.find?_cons_of_pos (by simpa [e1, e2] using hx)]; rfl
      · rw [List.find?_cons_of_neg (by simpa using hx)] at ha
        rw [List.set_cons_zero, List.find?_cons_of_neg (by simpa [e1, e2] using hx)]
        exact ⟨a, ha, rfl⟩
    · simp only [List.getElem?_cons_succ] at hl
      rw [List.set_cons_succ]
      by_cases hx : p (x.party, x.nonce)
      · rw [List.find?_cons_of_pos (by simpa using hx)] at ha
        cases ha
        exact ⟨_, by rw [List.find?_cons_of_pos (by simpa using hx)]; rfl, rfl⟩
      · rw [List.find?_cons_of_neg (by simpa using hx)] at ha
        rw [List.find?_cons_of_neg (by simpa using hx)]
        exact ih hl ha
theorem dith_eq {l : Link Tri} {j : Sit} {n : ℕ} (et : l.task = tP S.key) (en : l.n = n + 1)
    (es : l.seeds.length = if j ∈ (tP S.key).rounders then (tP S.key).candidates else 0) :
    (if l.n = 2 then dithAt l else 0) = (if n = 1 then dithP (tP S.key) j else 0) := by
  rw [en]
  by_cases h1 : n = 1
  · rw [if_pos (by omega), if_pos h1]
    funext c
    simp only [dithAt, dithP, es, et]
    split_ifs <;> simp_all
  · rw [if_neg (by omega), if_neg h1]
theorem closes_packed {l : Link Tri} {S' : Finset Sit} {key : KeyInfo} {K k w : ℕ} {T : Finset ℕ}
    (e : l.task = .batch S' key ⟨K, k + 1, w, T⟩) (h0 : l.attempts = 0) (hs0 : l.start = 0) :
    closes l = (decide (l.n = 17) && decide (l.party ∉ dealtTo l.task true)) := by
  rw [closes, Link.fields, if_pos h0, e, hs0]
  generalize l.n = n
  cases l.fast
  all_goals rcases lt_or_ge n 18 with lt | ge
  all_goals first
    | (interval_cases n <;> simp [Task.rounds, Task.slots, Task.receivers, h0])
    | (rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)]; simp; omega)
theorem open_eq {l₂ : Link Tri} {j : Sit} {n : ℕ} (et : l₂.task = tP S.key) (en : l₂.n = n) (es : l₂.party = j) (e0 : l₂.attempts = 0)
    (est : l₂.start = 0) : (!closes l₂) = !(decide (n = 17) && decide (j ∉ (tP S.key).holders)) := by
  rw [closes_packed et e0 est, en, es, et, dealtTo, if_pos rfl]
  congr 2
  simp [Finset.mem_sort]

theorem round_step {T₁ : Table Tri} {rid₁ : Dig} {wd : Sit → MoulinMajority.Vals} {tab : Wit.Tab kit} (ok : S.Ok) (E : PkEarly)
    (mach : Mach2 S.g T₁ S.T rid₁ S.rid wd tab h L) (hrid : ridOf S.ν h parts = List.ofFn S.rid) (hν : ∀ i, (S.ν i).length = 64)
    {pk ro rc K lv w m} (M : MidP S L parts pk ro rc K lv w m) (j : Sit) (hn : lv j < 17) :
    ∃ y w' m', L.Makes (moveP S (lv j) j) (w, m) (some y) (w', m') ∧ MidP S L parts pk ro rc K (update lv j (lv j + 1)) w' m' ∧
      (lv j = 16 → j ∉ (tP S.key).holders → y.length = 32 * #(tP S.key).holders) := by
  obtain ⟨⟨e1, e2, e3⟩, lk, ⟨tb, kl, ra⟩, mt⟩ := M
  obtain ⟨l, hl, W, ea, ef, elast, eo, es, ens, enr⟩ := lk j
  generalize hnn : lv j = n at hn W elast eo enr
  have op : l.isOpen := by rw [eo]; simp; omega
  have hn18 : n < 18 := by omega
  obtain ⟨y, w', s', said, l₂, mk, kp, q, p1, p2, p3, s2, f2, sd2, ns2, pass, nopass, sent, runs, rc2, lk2⟩ :=
    pk_replies R5.Below S.g h L w m S.key S.B S.X S.given S.ν (fun _ _ => []) parts S.f (cP j) j n l
      (fun said z' => said = .sent (S.B (n + 1) j) ∧ z'.1.tables = [] ∧ R5.OnBytes.Frame (.inl (cP j)) (L.core m) z' ∧
        z'.2.runs.length = (L.core m).2.runs.length ∧ z'.2.stored = (L.core m).2.stored ∧ S.RunAt z' j (n + 1) (cP j))
      hn18 hν hl W op elast (fun _ i => mt i) (fun l' s₁ W' ea' es' cs mk' => by
        have ra₁ := ra j; rw [hnn] at ra₁
        obtain ⟨z', sup, t', fr, rl, rr, ra'⟩ := E S ok (L.core s₁) j n (cP j) hn (cs ▸ tb) (cs ▸ ra₁)
        have hr : heardP (tP S.key) (at' (tP S.key) n) (S.B n) S.ν (S.X n) (ridOf S.ν h parts) (if n = 0 then some S.f else none) =
            S.got n := by rw [hrid]; rfl
        have hnm : (if l'.n = 1 then namedOf S.T l'.party else fun _ => none) = (if n = 0 then namedOf S.T j else fun _ => none) := by
          rw [W'.2.2.2.1, W'.1]; exact if_congr (by omega) rfl rfl
        obtain ⟨m', act, cm, kp'⟩ := mach.2.2.2.2.2.2.1 l' (S.got n) (S.mine n j) s₁ (cP j) _ _ (ea'.trans ea)
          ⟨S.key, ⟨4, 2, 3, {1, 2, 3}⟩, W'.2.1, by decide⟩ ((W'.2.2.2.2.2.2.2 (by omega)).1.trans hrid)
          (fun e => mk' (by rw [W'.2.2.2.1] at e; omega)) (by
            rw [hnm, dith_eq (j := j) W'.2.1 W'.2.2.2.1 (by rw [es']; exact es)]; exact sup)
        refine ⟨_, m', by rw [hr]; exact act, kp', ?_⟩
        rw [cm]; exact ⟨rfl, t', cs ▸ fr, cs ▸ rl, cs ▸ rr, ra'⟩)
  obtain ⟨hs, t', fr, rl, rr, ra'⟩ := q
  have np : ¬ (L.core m).2.runs.length < (L.core s').2.runs.length := by rw [rl]; exact lt_irrefl _
  obtain ⟨W₂, ea₂⟩ := nopass np
  obtain ⟨la, lo⟩ := sent _ hs
  refine ⟨y, w', s', mk, ⟨⟨p1.trans e1, p2.trans e2, ?_⟩, fun i => ?_, ⟨t', rl.trans kl, fun i => ?_⟩, fun i => ?_⟩,
    fun h16 hk => ?_⟩
  · rw [rc2, if_neg (by rw [rr]; exact lt_irrefl _), List.nil_append, e3]
  · by_cases e : i = j
    · subst e
      refine ⟨l₂, by rw [p3]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1, ?_⟩
      rw [update_self]
      refine ⟨W₂, ea₂.trans ea, f2.trans ef, la, lo.trans (open_eq W₂.2.1 W₂.2.2.2.1 W₂.1 W₂.2.2.2.2.1 W₂.2.2.2.2.2.1), sd2 ▸ es,
        fun x hx => kp.2 _ (ens x (sd2 ▸ hx)), fun _ k hk => ?_⟩
      split_ifs at runs with n0
      · exact runs k hk
      · rw [runs]; exact kp.2 _ (enr (by omega) k hk)
    · obtain ⟨x, hx, hh⟩ := lk i
      refine ⟨x, by rw [p3, List.getElem?_set_ne (cP_inj.ne (Ne.symm e))]; exact hx, ?_⟩
      rw [update_of_ne e]
      exact hh.mono kp.2
  · by_cases e : i = j
    · subst e; rw [update_self]; exact ra'
    · rw [update_of_ne e]
      obtain ⟨h1, x, hx, rest⟩ := ra i
      exact ⟨h1, x, by rw [fr.1 (cP i) (by simpa using cP_inj.ne (Ne.symm e))]; exact hx, rest⟩
  · obtain ⟨a, ha, af⟩ := mt i
    obtain ⟨a', ha', af'⟩ := find_set (p := fun z => z.1 = i ∧ S.ν i = z.2) hl (s2.trans W.1.symm) (W₂.2.2.2.2.2.2.1.trans W.2.2.2.2.2.2.1.symm) f2
      (a := a) (by simpa using ha)
    exact ⟨a', by rw [p3]; simpa using ha', af'.trans af⟩
  · have n16 : n = 16 := hnn ▸ h16
    have hf : l₂.fields = [.echo "locked" (tP S.key).partyList (dealtTo (tP S.key) true)] := by
      rw [Link.fields, if_pos W₂.2.2.2.2.1, W₂.2.1, W₂.2.2.2.1, n16]; rfl
    rw [lk2 _ hs _ _ _ hf (by rw [W₂.1, tP_olds]; exact (Finset.mem_sort _).2 (mem_univ _))
      (by rw [W₂.1]; simpa [dealtTo] using hk)]
    simp [dealtTo]
end MoulinHelped.ByteMove.PkWit.Pass
