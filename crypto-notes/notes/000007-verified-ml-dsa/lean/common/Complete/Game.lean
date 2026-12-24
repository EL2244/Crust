import Complete.Reply
import Signer.JoinOne
/-! In the game on the specification, a key or a reply is empty with small chance. -/
namespace MlDsa.Complete
open Skel Skel.Dist Skel.Prog Classical Signer Signer.Spec PPf Lang Join
open Problems (Y bytesOf unifT)
open Cover (Rets)
attribute [local irreducible] Spec.keygen Spec.sign Spec.signMu hash Fips.verify Fips.keyGen Fips.signMu reply test

theorem supp_map' {α β : Type} {T : Orc α} {f : α → β} {τ : Tab} {r} (h : ((T.map f).run (lazy uY) τ).Supp r) :
    ∃ a, (T.run (lazy uY) τ).Supp (a, r.2) ∧ r.1 = f a := by
  obtain ⟨r', a, b⟩ := supp_run_bind h
  rw [supp_pure b]; exact ⟨r'.1, a, rfl⟩
theorem rets_supp {α : Type} {p : α → Prop} {T : Orc α} (h : Rets p T) {τ : Tab} {r} (k : (T.run (lazy uY) τ).Supp r) : p r.1 := by
  induction T generalizing τ with
  | ret a => rw [supp_pure k]; exact h
  | ask x f ih => obtain ⟨s, -, k⟩ := supp_bind k; exact ih _ (h _) k
  | coin d f ih => obtain ⟨s, a, k⟩ := supp_bind k; exact ih _ (h _ a) k
/-- A step keeps keys and log, adds a key, or adds an entry to the log. -/
theorem step_supp {w : World} {c : Cmd} {τ : Tab} {r} (h : ((step exec w c).run (lazy uY) τ).Supp r) :
    (r.1.2.keys = w.keys ∧ r.1.2.log = w.log) ∨
    (∃ ξ l, ((keygen ξ).run (lazy uY) τ).Supp (l, r.2) ∧ r.1.2.keys = w.keys ++ [reply l] ∧ r.1.2.log = w.log ∧ c = .make) ∨
    ∃ g q ext M rnd k l, w.keys[g]? = some k ∧ k.1 ≠ [] ∧ List.length rnd = 32 ∧ ((sign q ext k.2 M rnd).run (lazy uY) τ).Supp (l, r.2) ∧
      r.1.2.keys = w.keys ∧ r.1.2.log = (g, ext, M, (reply l).1) :: w.log := by
  cases c with
  | xof p => obtain ⟨s, -, k⟩ := supp_bind h; rw [supp_pure k]; exact .inl ⟨rfl, rfl⟩
  | expose g => rw [supp_pure h]; exact .inl ⟨rfl, rfl⟩
  | make =>
    obtain ⟨ξ, -, k⟩ := supp_bind h
    obtain ⟨l, a, b⟩ := supp_map' k
    rw [b]; exact .inr (.inl ⟨_, l, a, rfl, rfl, rfl⟩)
  | again g =>
    simp only [step] at h
    split at h
    · obtain ⟨l, -, b⟩ := supp_map' h; rw [b]; exact .inl ⟨rfl, rfl⟩
    · rw [supp_pure h]; exact .inl ⟨rfl, rfl⟩
  | sign g q ext M rnd =>
    simp only [step] at h
    split at h
    · next e =>
      obtain ⟨l, a, b⟩ := supp_map' h
      rw [b]; exact .inr (.inr ⟨g, q, ext, _, _, _, l, e, List.cons_ne_nil _ _, Problems.PF.bytesOf_length rnd, a, rfl, rfl⟩)
    · rw [supp_pure h]; exact .inl ⟨rfl, rfl⟩

def Asked (ext : Bool) (M : Bytes) : Prop := if ext then M.length = 64 else Params.signs M = true
theorem sign_empty {rows q ext} {sk M rnd : Bytes} {τ : Tab} {r} (hs : 64 ≤ sk.length) (hM : Asked ext M) (hr : rnd.length = 32)
    (k : Knows rows sk τ) (h : ((sign q ext sk M rnd).run (lazy uY) τ).Supp r) (e : (reply r.1).1 = []) : Failed rows sk r.2 := by
  cases ext
  · rw [(sign_eq hM q).1] at h
    obtain ⟨s, a, b⟩ := supp_run_bind h
    exact signMu_empty hs (rets_supp (hash_rets ..) a).1 hr ⟨k.1, fun O hO => k.2 O ((run_supp a).1.over hO)⟩ b e
  · rw [sign_ext hM] at h; exact signMu_empty hs hM hr k h e
theorem Failed.grown {rows sk} {τ τ' : Tab} (h : Failed rows sk τ) (g : Grown τ τ') : Failed rows sk τ' := by
  obtain ⟨p, a, b, c⟩ := h
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 b
  exact ⟨p, a, by rw [g.2 _ _ e]; nofun, fun O hO => c O (g.over hO)⟩
theorem Failed.load {rows sk} {τ : Tab} (h : Failed rows sk τ) : 1 ≤ load uY (test rows sk) (Start sk) τ :=
  have ⟨_, a, b, c⟩ := h
  Rat.le_trans (yes_sure uY_ne c) (le_load a b)
theorem eps_nonneg (L : Nat) : 0 ≤ eps L :=
  Rat.add_nonneg (div_nonneg' (by decide) (Rat.pow_nonneg (by decide))) (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))

theorem add_le {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by grind

/-- Key g is empty, or a reply under it is. -/
def Bad (g : Nat) (w : World) : Prop :=
  ∃ k, w.keys[g]? = some k ∧ (k.1 = [] ∨ ∃ e ∈ w.log, e.1 = g ∧ Asked e.2.1 e.2.2.1 ∧ e.2.2.2 = [])
variable {F : Type} (ha : Accept) (hc : Call)
include ha hc
/-- After key g is made. -/
theorem late (A : Prog Cmd Ans F) {w : World} {τ : Tab} {g m L : Nat} {k} (e : w.keys[g]? = some k) (n : k.1 ≠ []) (hs : 64 ≤ k.2.length)
    (s : Sound k.2 τ) (b : ∀ e ∈ w.log, e.1 ≠ g) (hm : A.Budget work m) (hL : τ.length + m ≤ L) :
    ((A.via (step exec) w).run (lazy uY) τ).E (fun r => ind (decide (Bad g r.1.2))) ≤ L * eps L := by
  obtain ⟨rows, kn, z, le⟩ := sound ha hc s
  have main := load_le uY_ne (eps_nonneg L) (le L) _ (Budget.via step_budget hm w) τ hL
  rw [load_zero z, Rat.zero_add] at main
  refine Rat.le_trans (E_mono_supp fun r hr => ?_) (Rat.le_trans main
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) (eps_nonneg L)))
  have inv := via_supp (fun w τ => w.keys[g]? = some k ∧ Knows rows k.2 τ ∧ (Bad g w → Failed rows k.2 τ)) (fun w τ c r ⟨a, b, d⟩ h => by
    have gr := (run_supp h).1
    have up : ∀ {w' : World}, w'.keys[g]? = some k → w'.log = w.log → Bad g w' → Failed rows k.2 r.2 := fun x y ⟨k', u, v⟩ =>
      (d ⟨k', by rw [a, ← x, u], y ▸ v⟩).grown gr
    have kn : Knows rows k.2 r.2 := ⟨b.1, fun O hO => b.2 O (gr.over hO)⟩
    rcases step_supp h with ⟨x, y⟩ | ⟨ξ, l, -, x, y, -⟩ | ⟨g', q, ext, M, rnd, k', l, e', -, hr, s, x, y⟩
    · exact ⟨x ▸ a, kn, up (x ▸ a) y⟩
    · have : r.1.2.keys[g]? = some k := by rw [x, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a]
      exact ⟨this, kn, up this y⟩
    · refine ⟨x ▸ a, kn, fun ⟨k₁, u, v⟩ => ?_⟩
      rw [x, a] at u
      cases u
      obtain ⟨z, m, i, j, o⟩ := v.resolve_left n
      rw [y] at m
      rcases List.mem_cons.1 m with rfl | m
      · cases (show g' = g from i)
        rw [a] at e'
        cases e'
        exact sign_empty hs j hr b s o
      · exact (d ⟨k, a, .inr ⟨z, m, i, j, o⟩⟩).grown gr)
    A ⟨e, kn, fun ⟨k', u, v⟩ => by
      rw [e] at u; cases u
      obtain ⟨z, m, i, -⟩ := v.resolve_left n
      exact absurd i (b z m)⟩ hr
  by_cases c : Bad g r.1.2
  · exact Rat.le_trans (ind_le_one _) (inv.2.2 c).load
  · rw [decide_eq_false c]; exact load_nonneg _
/-- Before key g is made. -/
theorem early (hk : Made) (A : Prog Cmd Ans F) {g L : Nat} {w : World} {τ : Tab} {m : Nat} (e : w.keys.length ≤ g)
    (b : ∀ e ∈ w.log, e.1 < w.keys.length) (hm : A.Budget work m) (hL : τ.length + m ≤ L) :
    ((A.via (step exec) w).run (lazy uY) τ).E (fun r => ind (decide (Bad g r.1.2))) ≤
      1 / 2 ^ keyBits + (L : Rat) / 2 ^ 240 + L * eps L := by
  have p1 : (0 : Rat) ≤ 1 / 2 ^ keyBits := div_nonneg' (by decide) (Rat.pow_nonneg (by decide))
  have p2 : (0 : Rat) ≤ (L : Rat) / 2 ^ 240 := div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))
  have p3 : (0 : Rat) ≤ L * eps L := Rat.mul_nonneg Rat.natCast_nonneg (eps_nonneg L)
  have pos := Rat.add_nonneg (Rat.add_nonneg p1 p2) p3
  induction A generalizing w τ m with
  | ret a =>
    simp only [via, run, E_pure]
    rw [decide_eq_false fun ⟨k, u, _⟩ => by rw [List.getElem?_eq_none e] at u; cases u]
    exact pos
  | coin d f ih => simp only [via, run, E_bind]; exact d.E_le_const pos fun x hx => ih x e b (hm x hx) hL
  | ask c f ih =>
    rw [via, E_run_bind]
    have room : ∀ r, ((step exec w c).run (lazy uY) τ).Supp r → r.2.length + (m - work c) ≤ L := fun r h => by
      have := (run_supp h).2.1 _ (step_budget w c); have := hm.1; omega
    by_cases now : c = .make ∧ w.keys.length = g
    · obtain ⟨rfl, rfl⟩ := now
      refine Rat.le_trans (E_mono_supp (g := fun r => ind (decide (¬ ((r.1.2.keys.getD w.keys.length ([], [])).1 ≠ [] ∧
        Sound (r.1.2.keys.getD w.keys.length ([], [])).2 r.2))) + L * eps L) fun r h => ?_) ?_
      · rcases step_supp h with ⟨x, -⟩ | ⟨ξ, l, s, x, y, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, x, _⟩
        · have := (rets_supp (step_rets w .make) h).2.1; rw [x, Cmd.isMake] at this; omega
        · have at' : r.1.2.keys[w.keys.length]? = some (reply l) := by rw [x]; exact List.getElem?_concat_length
          rw [List.getD_eq_getElem?_getD, at', Option.getD_some]
          by_cases c : (reply l).1 ≠ [] ∧ Sound (reply l).2 r.2
          · have len := ((rets_supp (keygen_fine ξ) s).2 c.1).1
            have := late ha hc (f r.1.1) at' c.1 (by rw [len]; decide) c.2 (fun e he => Nat.ne_of_lt (b e (y ▸ he))) (hm.2 _) (room r h)
            rw [decide_eq_false (not_not_intro c), ind_false, Rat.zero_add]
            exact this
          · have := E_test_le_one (((f r.1.1).via (step exec) r.1.2).run (lazy uY) r.2) (test_ind fun r => decide (Bad w.keys.length r.1.2))
            rw [decide_eq_true c, ind_true]
            grind
        · have := (rets_supp (step_rets w .make) h).2.1; rw [x, Cmd.isMake] at this; omega
      · rw [E_add]
        refine add_le (Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (hk τ) (Rat.add_le_add_left.2 ?_))) (E_le_const _ p3 fun _ _ => Rat.le_refl)
        · simp only [step, run, E_bind]
          refine E_congr _ fun ξ => (E_run_map ..).trans (E_congr _ fun r => ?_)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
        · rw [Rat.div_def, Rat.div_def]
          exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) (inv_nonneg' (Rat.pow_nonneg (by decide)))
    · refine E_le_const _ pos fun r h => ?_
      rcases step_supp h with ⟨x, y⟩ | ⟨ξ, l, s, x, y, z⟩ | ⟨g', q, ext, M, rnd, k', l, e', -, hr, s, x, y⟩
      · exact ih _ (x ▸ e) (x ▸ y ▸ b) (hm.2 _) (room r h)
      · have len : r.1.2.keys.length = w.keys.length + 1 := by rw [x, List.length_append]; rfl
        have : w.keys.length ≠ g := fun u => now ⟨z, u⟩
        exact ih _ (by omega) (fun e he => by have := b e (y ▸ he); omega) (hm.2 _) (room r h)
      · refine ih _ (x ▸ e) (fun e he => ?_) (hm.2 _) (room r h)
        rw [y] at he
        rw [x]
        exact (List.mem_cons.1 he).elim (fun u => u ▸ (List.getElem?_eq_some_iff.1 e').1) (b e)
end MlDsa.Complete
