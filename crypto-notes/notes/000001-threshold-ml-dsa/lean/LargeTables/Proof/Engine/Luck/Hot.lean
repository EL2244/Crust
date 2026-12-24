import LargeTables.Proof.Engine.Luck.Frozen
import LargeTables.Proof.Engine.Luck.Form

/-! Views that the table holds, and lucky answers. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common Setting
open scoped ENNReal Polynomial
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {s s' : Pub G} {d : Draw G} {T : Tab (Hash.Ans G)}

/-- The table holds the calls of the chain from the name to the digest. -/
inductive Leads (T : Tab (Hash.Ans G)) (rid : G.Dg) : G.Seen → G.Dg → Prop
  | base : Leads T rid [] rid
  | step {v g e a} : Leads T rid v g → T (.chain v.length g e) = some a → Leads T rid (v ++ [(e, a.2)]) a.1
theorem Leads.head {rid v g e c} (h : Leads T rid v g) (h₀ : v[0]? = some (e, c)) : T (.chain 0 rid e) ≠ none := by
  induction h with
  | base => cases h₀
  | @step v g e' a l t ih =>
    cases l with
    | base => cases h₀; exact t ▸ nofun
    | step => exact ih (by rwa [List.getElem?_append_left (by simp)] at h₀)
theorem Leads.unique (ap : s.Apart) {rid rid' v v' g g'} (h : Leads s.tab rid v g) (h' : Leads s.tab rid' v' g') (e : g = g')
    (l : v.length = v'.length ∨ (v ≠ [] ∧ v' ≠ [])) : rid = rid' ∧ v = v' := by
  induction h generalizing v' g' with
  | base => cases h' with
    | base => exact ⟨e, rfl⟩
    | step => simp at l
  | @step v g x a _ t ih => cases h' with
    | base => simp at l
    | @step v' g' x' a' h' t' =>
      have := ap _ _ _ _ _ t t' rfl (congrArg some e.symm)
      injection this with e₁ e₂ e₃
      obtain ⟨r, rfl⟩ := ih h' e₂ (.inl e₁)
      subst e₂ e₃; cases t.symm.trans t'; exact ⟨r, rfl⟩
theorem Leads.old {z a} (hz : T z = none) (nc : ¬ Clash X T z a) {rid v g} (h : Leads (update T z (some a)) rid v g) : Leads T rid v g ∨
    ∃ v₀ g₀ e b, (⟨z, a⟩ : (z : G.Hash) × Hash.Ans G z) = ⟨.chain v₀.length g₀ e, b⟩ ∧ Leads T rid v₀ g₀ ∧ v = v₀ ++ [(e, b.2)] ∧ g = b.1 := by
  induction h with
  | base => exact .inl .base
  | @step v g e b _ t ih =>
    rcases ih with ih | ⟨v₀, g₀, e₀, b₀, u, -, -, rfl⟩
    · by_cases k : Hash.chain v.length g e = z
      · subst k; rw [update_self] at t; cases t; exact .inr ⟨v, g, e, _, rfl, ih, rfl, rfl⟩
      · rw [update_of_ne k] at t; exact .inl (.step ih t)
    · cases u
      refine absurd ⟨hz, b₀.1, rfl, .inr ⟨.chain v.length b₀.1 e, ?_, rfl⟩⟩ nc
      refine or_iff_not_imp_right.2 fun k => ?_
      rw [update_of_ne k] at t; exact t ▸ nofun

variable (C C') (ω : Omega G)
/-- The view begins with the notes of all honest parties. -/
def Noted (s : Pub G) (rid : G.Dg) (v : G.Seen) : Prop := ∃ n c, v[0]? = some (.notes n, c) ∧
  ∀ l ∉ C, ∃ p, s.past rid l = some p ∧ p.L.prog.depth ≤ p.L.taken ∧ n l = p.L.note
def pts (s : Pub G) (p : Past G) : G.H → G.Pts := (s.snap p).points C C' false ω.1
/-- The newest weights or coin of the view hide an error. -/
def Hides (P : G.Program) (y : G.H → G.Pts) (v : G.Seen) : Prop := ∃ ρ ∈ P.rings,
  (v.length = 1 ∧ (∃ z : G.Row ρ, P.rowValue (through Cᶜ y) z ≠ 0) ∧ P.error (through Cᶜ y) v ρ 0 = 0) ∨
  ∃ i < (P.blocks ρ).length, v.length = i + 2 ∧ P.error (through Cᶜ y) v ρ i ≠ 0 ∧ P.error (through Cᶜ y) v ρ (i + 1) = 0
/-- The weights c hide points that do not fit. -/
def Masks (P : G.Program) (y : G.H → G.Pts) (c : G.Coins) : Prop := ¬ P.FitsOn Cᶜ y ∧ ∀ ρ ∈ P.rings, ∃ r : (G.Λ ρ)[X], r.natDegree ≤ G.f' ∧ ∀ l ∉ C,
  r.eval (algebraMap _ _ ((G.kind ρ).pts.x l)) = P.formPoint l (y l) c ρ
def Hot (s : Pub G) : Prop := ∃ rid j p v g, s.past rid j = some p ∧ Leads s.tab rid v g ∧ Noted C s rid v ∧
  (Hides C p.L.prog (pts C C' ω s p) v ∨ ∃ c, s.tab (.form g) = some c ∧ Masks C p.L.prog (pts C C' ω s p) c)
/-- A lucky answer. -/
def Strike (s : Pub G) : (z : G.Hash) → Hash.Ans G z → Prop
  | .name _, _ => False
  | .chain r g e, a => ∃ rid j p v, s.past rid j = some p ∧ Leads s.tab rid v g ∧ v.length = r ∧ Hides C p.L.prog (pts C C' ω s p) (v ++ [(e, a.2)])
  | .form g, c => ∃ rid j p v, s.past rid j = some p ∧ Leads s.tab rid v g ∧ v ≠ [] ∧ Masks C p.L.prog (pts C C' ω s p) c
variable {C C' ω}

theorem honest (b : Base C X s) {rid j p} (e : s.past rid j = some p) : j ∉ C := let ⟨_, _, _, y⟩ := past_iff.1 e; (b.runs _ _ _ _ y).honest
/-- A step that leaves the flags down makes a view hot by a lucky answer only. -/
theorem hot_step (g : Given G C C' X η) (st : Step C X s s' d) (b : Base C X s) (b' : Base C X s') (k : Clean s) (k' : Clean s') (nc : ¬ s'.clash)
    (ne : ¬ s'.early) (h : Hot C C' ω s') : Hot C C' ω s ∨ ∃ z a, d = .hash z a ∧ s.tab z = none ∧ Strike C C' ω s z a := by
  obtain ⟨rid, j, p', v, dg, hp', ld, ⟨n, c₀, h₀, nt⟩, bad⟩ := h
  have old (l) (hl : l ∉ C) : ∃ q q', s.past rid l = some q ∧ s'.past rid l = some q' ∧ Kept q q' ∧ q.L.prog.depth ≤ q.L.taken ∧ n l = q.L.note := by
    obtain ⟨q', u, t, m⟩ := nt l hl
    rcases st.2.1.late g b' k u t with ⟨q, w, t⟩ | ⟨_, _, _, _, _, x⟩
    · obtain ⟨q'', u', kp⟩ := st.2.1.past b k' w
      cases u.symm.trans u'
      exact ⟨q, q', w, u, kp, t, m.trans (kp.late t).2⟩
    · exact absurd (x ⟨n, ld.head h₀, nt⟩) ne
  obtain ⟨p, _, hp, u, kp, -⟩ := old j (honest b' hp')
  cases hp'.symm.trans u
  have nt' {v : G.Seen} (h₀ : v[0]? = some (.notes n, c₀)) : Noted C s rid v := ⟨n, c₀, h₀, fun l hl => let ⟨q, _, a, _, _, x⟩ := old l hl; ⟨q, a, x⟩⟩
  have same : pts C C' ω s' p' = pts C C' ω s p := by
    obtain ⟨m, a, -, y⟩ := past_iff.1 hp
    have kn := st.2.2 (b.runs _ _ _ _ y).known
    funext l
    simp only [pts, Snap.points, Pub.snap, Snap.table, kn, kp.fixed.1, b.past_rid hp, b'.past_rid hp']
    by_cases hl : l ∈ C
    · have x : s.past rid l = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => honest b e hl
      have x' : s'.past rid l = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => honest b' e hl
      rw [x, x']
    · obtain ⟨q, q', a, a', kq, t, -⟩ := old l hl
      obtain ⟨f₁, f₂, f₃, f₄⟩ := kq.fixed
      simp only [a, a', Option.map_some, Option.getD_some, Past.as, Bool.false_eq_true, if_false, Live.points, Live.drafts, f₁, f₂, f₃, f₄, (kq.late t).1]
  rw [same, kp.fixed.1] at bad
  have stay (t : s'.tab = s.tab) : Hot C C' ω s := ⟨rid, j, p, v, dg, hp, t ▸ ld, nt' h₀, t ▸ bad⟩
  cases d with
  | hash z a =>
    obtain ⟨t, ag, -, cl⟩ := st.1
    rcases hz : s.tab z with _ | a'
    swap
    · exact .inl (stay (by rw [t, ag a' hz, ← hz, update_eq_self]))
    have nc' : ¬ Clash X s.tab z a := fun x => nc (cl.2 (.inr x))
    rw [t] at ld bad
    have ld' := ld.old hz nc'
    clear ld
    rcases ld' with ld | ⟨v₀, g₀, e, a', u, ld, rfl, rfl⟩
    · rcases bad with bad | ⟨c, u, bad⟩
      · exact .inl ⟨rid, j, p, v, dg, hp, ld, nt' h₀, .inl bad⟩
      · by_cases w : Hash.form dg = z
        · subst w; rw [update_self] at u; cases u
          exact .inr ⟨_, _, rfl, hz, rid, j, p, v, hp, ld, (by rintro rfl; cases h₀), bad⟩
        · rw [update_of_ne w] at u; exact .inl ⟨rid, j, p, v, dg, hp, ld, nt' h₀, .inr ⟨c, u, bad⟩⟩
    · cases u
      rcases bad with bad | ⟨c, u, -⟩
      · exact .inr ⟨_, _, rfl, hz, rid, j, p, v₀, hp, ld, rfl, bad⟩
      · rw [update_of_ne (show Hash.form _ ≠ Hash.chain _ _ _ from nofun)] at u
        exact absurd ⟨hz, a'.1, rfl, .inr ⟨.form a'.1, .inl (u ▸ nofun), rfl⟩⟩ nc'
  | _ => exact .inl (stay st.1.1)

/-- A lucky state is hot. -/
theorem hot_of_lucky (b : Base C X s) (k : Clean s) (h : Lucky C C' false ω s) : Hot C C' ω s := by
  obtain ⟨rid, j, p, hp, lv, nt, bad⟩ := h
  have r := b.past_rid hp
  obtain ⟨m, a, -, y⟩ := past_iff.1 hp
  have rb := b.runs _ _ _ _ y
  have len : p.L.prog.height + 1 ≤ p.L.seen.length := by rw [rb.shaped.seen]; unfold pubs Live.levels at *; split_ifs <;> omega
  have ld : ∀ i ≤ p.L.seen.length, Leads s.tab rid (p.L.seen.take i) (p.digest i) := fun i hi => by
    induction i with
    | zero => exact r ▸ .base
    | succ i ih =>
      have e : p.L.seen[i]? = some (p.L.seen[i].1, p.L.seen[i].2) := by simp
      have := Leads.step (a := (_, _)) (ih (by omega)) (by rw [List.length_take_of_le (by omega)]; exact rb.tabled.chain _ _ _ e)
      rwa [← List.take_succ_eq_append_getElem] at this
  have nt' (i) (hi : 1 ≤ i) : Noted C s rid (p.L.seen.take i) := by
    have e : p.L.seen[0]? = some (p.L.seen[0].1, p.L.seen[0].2) := by simp
    have kd := rb.shaped.kinds _ _ _ e
    generalize p.L.seen[0].1 = x at e kd
    cases x with
    | notes n =>
      refine ⟨n, _, by rw [List.getElem?_take_of_lt hi]; exact e, fun l hl => ?_⟩
      obtain ⟨q, u, t⟩ := nt n _ e l hl
      have u' : s.past rid l = some q := r ▸ u
      obtain ⟨_, _, -, y'⟩ := past_iff.1 u'
      exact ⟨q, u', same_prog k.apart rb (b.runs _ _ _ _ y') (r.trans (b.past_rid u').symm) ▸ t⟩
    | _ => simp at kd
  rcases bad with ⟨-, ρ, hρ, rows, err⟩ | ⟨lt, bad⟩
  · have le : (p.L.prog.blocks ρ).length ≤ p.L.prog.height := le_sup (f := fun ρ => (p.L.prog.blocks ρ).length) hρ
    have ex : ∃ i, p.L.prog.error (through Cᶜ (pts C C' ω s p)) p.L.seen ρ i = 0 := ⟨_, err⟩
    have f₁ := Nat.find_spec ex
    have f₂ : Nat.find ex ≤ _ := Nat.find_min' ex err
    have f₃ := fun m => @Nat.find_min _ _ ex m
    generalize Nat.find ex = i at f₁ f₂ f₃
    have cut (m) (hm : m ≤ i) := error_congr (P := p.L.prog) (ρ := ρ) (v := p.L.seen.take (i + 1)) (v' := p.L.seen) (through Cᶜ (pts C C' ω s p)) m
      fun u hu => List.getElem?_take_of_lt (by omega)
    refine ⟨rid, j, p, _, _, hp, ld (i + 1) (by omega), nt' _ (by omega), .inl ⟨ρ, hρ, ?_⟩⟩
    rw [List.length_take_of_le (by omega)]
    cases i with
    | zero => exact .inl ⟨rfl, rows, (cut 0 le_rfl).trans f₁⟩
    | succ i => exact .inr ⟨i, by omega, rfl, cut i (by omega) ▸ f₃ i (by omega), (cut _ le_rfl).trans f₁⟩
  · exact ⟨rid, j, p, _, _, hp, ld _ len, nt' _ (by omega), .inr ⟨_, rb.tabled.form lt, bad⟩⟩

end LargeTables.Engine.Luck
