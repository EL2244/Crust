import Twins.ProgrammedGameHop
import Twins.SetUpBudget
import Twins.ToyChances
/-! The game with a simulator is inhabited: one attempt in the toy. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] [Fintype K] {a : Par K}
def lf (a : Par K) (s : K) : (T K).C := .inl (.leaf (some a.k1) s)
/-- header, (step-1 message), two hidden leaves (columns: salt + secret), node, root, two steps, showing the first salt -/
def att (a : Par K) (ask : Bool) (r s : K) : SG (T K) K 2 :=
  .call (.inl (.hdr .mask 0 a.reg r 0)) fun h =>
  .ask (if ask then .one .mask 0 (.inl h.1) 0 else .com 0) <| .hide (lf a <| · + s) fun x => .hide (lf a <| · + s) fun y =>
  .call (.inl (.node (some a.k1) 0 x.1 y.1)) fun g => .call (.inl (.root (some a.k1) [g.1, 0])) fun ρ =>
  .call (.inl (.step (some a.k1) 0 0 (.one .mask 0 (.inl h.1) 0))) fun z =>
  .call (.inl (.step (some a.k1) 1 z.1 (.com ρ.1))) fun _ => .shw 0 fun _ => .stop
theorem att_ok (k : (S a).Keys (D0 a)) (ask r s) :
    (S a).Salted (1 / Fintype.card K) (att a ask r s) ((D0 a).map (·.1)) 7 ∧
    (att a ask r s).Tagged (fun _ => ()) (fun _ => ()) 0 := by
  have h1 : ∀ s, ∃ d i, (S a).cls (lf a s) = .node d i := fun s =>
    ⟨_, _, cls_parse (parse_cell k (e := .leaf false s) rfl)⟩
  have h2 : ∀ c, dens (fun y => lf a (y + s) = c) ≤ (Fintype.card K : ℝ)⁻¹ := fun c => by
    rw [dens, ← one_div]; gcongr
    exact_mod_cast Finset.card_le_one.2 fun x hx y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      simpa [lf] using hx.trans hy.symm
  simp [att, Salted, SG.Tagged, D0, h1, h2]
omit [Fintype K] in
/-- For all salts and every function: the attempt runs to its end and one leaf stays hidden; without
the step-1 message the steps close the salts, and both stay hidden. -/
theorem att_run (k : (S a).Keys (D0 a)) (r s) (ω : Fin 2 → K) (O : (T K).C → K × K) :
    (run (some ∘ O) ((S a).play ω (att a true r s) (st0 (D0 a)))).map (·.hs) = some [(1, lf a (ω 1 + s))] ∧
    (run (some ∘ O) ((S a).play ω (att a false r s) (st0 (D0 a)))).map (·.hs) =
      some [(1, lf a (ω 1 + s)), (0, lf a (ω 0 + s))] := by
  have c1 := fun i rk κ r ac => cls_parse (parse_cell k (e := .hdr i rk κ r ac) rfl)
  have c2 := fun l r => cls_parse (parse_cell k (e := .node false 0 l r) (c := .inl (.node (some a.k1) 0 l r)) rfl)
  have c3 := fun l r => cls_parse (parse_cell k (e := .root false [l, r]) (c := .inl (.root (some a.k1) [l, r])) rfl)
  have p4 := fun n p m => parse_cell k (e := .step (.inl false) n p m) (c := .inl (.step (some a.k1) n p m)) rfl
  have c4 := fun n p m => cls_parse (p4 n p m)
  have o0 : ∀ (b : Pb (T K)) y, (S a).Own b (.inl (.step (some a.k1) 0 0 y)) ↔ y ∈ b.rq := fun b y =>
    ⟨fun ⟨d, t, p, y', _, e, x, u, v⟩ => by
      rw [p4] at e; simp only [Option.some.injEq, Ent.step.injEq] at e
      obtain ⟨-, e, -, rfl⟩ := e
      cases List.length_eq_zero_iff.1 e.symm; cases u; exact v,
    fun m => ⟨false, [], 0, y, .nil, p4 _ _ _, y, rfl, m⟩⟩
  have o1 : ∀ y n lo (v : K × K) Hs y', (S a).Own ⟨[y], n, lo, (.inl (.step (some a.k1) 0 0 y), v) :: Hs⟩
      (.inl (.step (some a.k1) 1 v.1 y')) := fun y n lo v Hs y' =>
    ⟨false, [(y, (), v)], v.1, y', .cons (t := []) .nil ⟨_, List.mem_cons_self, p4 _ _ _⟩, p4 _ _ _, y, rfl,
      List.mem_cons_self⟩
  simp [att, play, scall, pcall, sask, shide, sshw, st0, c1, c2, c3, c4, o0, o1, Ent.cls]
/-- The extraction half on this game: all premises hold. -/
theorem att_end (h : a.k1 ≠ a.k2) (r s brn) :
    avg (fun ω => pr ((S a).play ω (att a true r s) (st0 (D0 a))) (D0 a) fun E => ¬ (S a).Won ω (att a true r s) (D0 a) brn E) ≤
      kapL False (1 / Fintype.card K) (fun _ : Bool => 4 / Fintype.card K) (fun _ => 2) (4 / Fintype.card K) 2
        ((S a).size (D0 a) + 7) + (2 : ℕ) * ((D0 a).length + (7 : ℕ)) * (1 / Fintype.card K) +
      avg fun ω => pr ((S a).play ω (att a true r s) (st0 (D0 a))) (D0 a) fun E => ¬ ((S a).now ω (att a true r s) (D0 a) E).bad ∧
        ∃ F, D0 a <:+ F ∧ F <:+ E ∧ (S a).Uses ((S a).marks ω (att a true r s) (D0 a) brn) F :=
  sim_game sound rare False.elim (keys h) freeStart (by simp [D0, parse_kdf]) (by positivity) (fun _ => by simp)
    (att_ok (keys h) true r s).1 (att_ok (keys h) true r s).2 brn
/-- **beside_sim, closed on this game**, any F: the prover's leaves hold s, the sampler is free of s and τ,
δ = 0 and prg = 0. -/
theorem att_closed (h : a.k1 ≠ a.k2) (r) (F : K → K × K) :
    (avg fun s => avg fun _ : Unit => avg fun ω => pr ((S a).play ω (att a true r s) (st0 (D0 a))) (D0 a) fun E =>
      ¬ (S a).Won ω (att a true r s) (D0 a) (fun _ W => F W.2 = F s) E) ≤ 320 / Fintype.card K := by
  have := beside_sim (light := False) (δ := 0) (A := 2) F (fun _ => S a) (fun x _ W => F W.2 = x)
    (fun s (_ : Unit) => att a true r s) (fun _ ν => (att a true r 0).prog ν 0 [])
    (fun _ => ⟨sound, rare, keys h, freeStart, by simp [D0, parse_kdf], size0⟩) False.elim (by positivity) (fun _ => by simp)
    (fun s _ => att_ok (keys h) true r s) (fun _ _ _ e => ⟨_, e⟩) fun s => by
      rw [avg_const, add_zero, avg, avg, ← Equiv.sum_comp (Equiv.addRight fun _ : Fin 2 => s) fun ν =>
        (S a).bBranch (fun _ W => F W.2 = F s) (D0 a) ((att a true r 0).prog ν 0 [])]
      simp [att, SG.prog]
  have z : ∀ brn ν, (S a).bBranch brn (D0 a) ((att a true r 0).prog ν 0 []) = 0 := fun brn ν =>
    val_only (x := fun c => c.isLeft) (fun _ D i ⟨u, _, _, ⟨o, _, y⟩, _⟩ => by
      obtain ⟨R, ⟨v, y, -⟩, -⟩ := seen_closed _ y
      obtain ⟨c, y, w⟩ := ask_iff.1 y
      cases y; simpa using i _ (List.mem_of_mem_filter (get_mem w))) (by simp [att, SG.prog, PG.Only, LazyTwins.get, lf])
      (by simp [D0])
  have p : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine this.trans ?_
  simp only [z, avg_const, kapL, ite_false, sub_zero, add_zero]
  refine (add_le_add (add_le_add (kap_le _) le_rfl) le_rfl).trans (le_of_eq ?_)
  simp [D0]; field_simp; norm_num
omit [Fintype K] in
/-- the toy's set-up meets SetUp -/
theorem setUp (mu : I → K) (reg tau) : SetUp (su reg) fun D => S (par mu reg tau D) :=
  ⟨fun r D x => by
    generalize par mu reg tau D = c, su_ends (mu := mu) (tau := tau) x = e
    subst e; simp [D0, parse_kdf], fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
end LazyTwins.Toy
