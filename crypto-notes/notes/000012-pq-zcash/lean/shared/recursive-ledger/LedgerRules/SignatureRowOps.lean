import LedgerRules.SignatureRowVerifier
import LedgerRules.LimbHomomorphism
/-! The row-saving forms of the design's circuit are the plain operations: sums of products in F and E, squares, Frobenius, eq tables. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.SignatureRow
open TowerField RowChecker Leaf
variable {ρ : Env}
def eadd (x y : K × K) : K × K := (x.1 ^^^ y.1, x.2 ^^^ y.2)
/-- (a + b z)(c + d z), z^2 = z + W -/
def emul (x y : K × K) : K × K := (kmul x.1 y.1 ^^^ kmul (kmul x.2 y.2) W, kmul x.1 y.2 ^^^ kmul x.2 y.1 ^^^ kmul x.2 y.2)
def E.v (ρ : Env) (x : E) : K × K := (x.a.v ρ, x.b.v ρ)
def F.v (ρ : Env) (x : F) : T := ⟨x.a.v ρ, x.b.v ρ, x.c.v ρ⟩
instance : CharP KK 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero k2
macro "kr" : tactic => `(tactic| (kq; grind))
@[simp] theorem v_sc (c x) : (sc c x).v ρ = kmul (x.v ρ) c := by
  unfold sc; split; rfl
  split; · simp [*]
  split <;> simp [*, v_ap, sem]
theorem v_add (x y : E) : (x + y).v ρ = eadd (x.v ρ) (y.v ρ) := Prod.ext (v_x2 ..) (v_x2 ..)
theorem v_c (x : E) (c) : (x.c c).v ρ = emul (x.v ρ) c := by
  rw [E.c, v_add]; simp only [E.v, E.k, E.z, eadd, emul, v_sc, v_x2]; congr 1 <;> kr
theorem cut_flat {n} (h : 0 < n) (l : List α) : (cut n l).flatten = l := by
  have : ∀ k, (R k fun i => (l.drop (n * i)).take n).flatten = l.take (n * k) := fun k => by
    induction k with
    | zero => simp [R]
    | succ k ih => simp only [R, List.range_succ, List.map_append, List.flatten_append] at ih ⊢; rw [ih, Nat.mul_succ, List.take_add]; simp
  rw [cut, this, List.take_of_length_le]
  have := Nat.div_add_mod (l.length + n - 1) n; have := Nat.mod_lt (l.length + n - 1) h; omega
theorem fold_cut {f : β → List α → β} {g : γ → α → γ} {φ : β → γ} (e : ∀ c l, φ (f c l) = l.foldl g (φ c)) (l c) : φ ((cut 8 l).foldl f c) = l.foldl g (φ c) := by
  conv_rhs => rw [← cut_flat (n := 8) (by omega) l, List.foldl_flatten]
  exact (List.foldl_hom φ fun c l => (e c l).symm).symm
theorem v_fdot (p c) : (fdot p c).v ρ = p.foldl (fun s x => fadd s (fmul (x.1.v ρ) (x.2.v ρ))) (c.v ρ) := fold_cut (fun c g => by
  have : ∀ (g : List (F × F)) (t : T), dotF ((g.flatMap fun x => x.1.l ++ x.2.l).map (·.v ρ) ++ [t.c0, t.c1, t.c2]) = g.foldl (fun s x => fadd s (fmul (x.1.v ρ) (x.2.v ρ))) t := fun g => by
    induction g using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton g x ih =>
      intro t; clear ih; induction g generalizing t with
      | nil => show fadd (fmul _ _) t = fadd t _; tf; exact add_comm _ _
      | cons y g ih =>
        have k : ∀ (l : List (F × F)) a b, l.foldl (fun s x => fadd s (fmul (x.1.v ρ) (x.2.v ρ))) (fadd a b) = fadd b (l.foldl (fun s x => fadd s (fmul (x.1.v ρ) (x.2.v ρ))) a) := fun l => by
          induction l with
          | nil => intro a b; show fadd a b = fadd b a; tf; ring
          | cons z l ih => intro a b; rw [List.foldl_cons, List.foldl_cons, ← ih]; congr 1; tf; ring
        rw [List.cons_append, List.foldl_cons, k, ← ih]; rfl
  rw [← this]; simp only [F.v, pack, R, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, v_out, sem, List.map_append]; rfl) p c
theorem v_dot (p c) : (dot p c).v ρ = p.foldl (fun s x => eadd s (emul (x.1.v ρ) (x.2.v ρ))) (c.v ρ) := fold_cut (fun c g => by
  split
  · have : ∀ (g : List (E × E)) (t : T) (s : K × K), let o := (g.map fun x => (pack x.1.l, pack x.2.l)).foldl (fun s x => fadd s (fmul (x.1.v ρ) (x.2.v ρ))) t
        eadd s (o.c0 ^^^ kmul o.c2 W, o.c1 ^^^ o.c2) = g.foldl (fun s x => eadd s (emul (x.1.v ρ) (x.2.v ρ))) (eadd s (t.c0 ^^^ kmul t.c2 W, t.c1 ^^^ t.c2)) := fun g => by
      induction g with
      | nil => exact fun _ _ => rfl
      | cons x g ih => intro t s; refine (ih _ s).trans ?_; rw [List.foldl_cons]; congr 1; simp only [eadd, emul, fadd, fmul, F.v, E.v, pack, E.l, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, v_cs]; congr 1 <;> kr
    have := this g ((default : F).v ρ) (c.v ρ); rw [← v_fdot] at this
    dsimp only; rw [v_add]; refine Eq.trans ?_ (this.trans ?_)
    · simp only [E.v, F.v, v_x2, v_sc]
    · congr 1; show eadd _ (0#64 ^^^ kmul 0#64 W, 0#64 ^^^ 0#64) = _; simp [eadd]
  · have : ∀ (g : List (E × E)) (s : K × K), (dotK ((g.flatMap fun x => [x.1.a, x.2.a, x.1.b, x.2.z.a]).map (·.v ρ) ++ [s.1]), dotK ((g.flatMap fun x => [x.1.a, x.2.b, x.1.b, x.2.z.b]).map (·.v ρ) ++ [s.2])) =
        g.foldl (fun s x => eadd s (emul (x.1.v ρ) (x.2.v ρ))) s := fun g => by
      have k : ∀ (f : E × E → List Tm) (_ : ∀ x, ∃ a b c d, f x = [a, b, c, d]) (g : List (E × E)) a b, dotK ((g.flatMap f).map (·.v ρ) ++ [a ^^^ b]) = b ^^^ dotK ((g.flatMap f).map (·.v ρ) ++ [a]) := fun f h g a b => by
        induction g with
        | nil => exact BitVec.xor_comm ..
        | cons x g ih => obtain ⟨_, _, _, _, e⟩ := h x; simp only [List.flatMap_cons, e, List.map_cons, List.cons_append, List.nil_append, dotK, ih]; kr
      induction g with
      | nil => exact fun _ => rfl
      | cons x g ih =>
        intro s; rw [List.foldl_cons, ← ih, eadd, k _ (fun _ => ⟨_, _, _, _, rfl⟩), k _ fun _ => ⟨_, _, _, _, rfl⟩]
        simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append, dotK, emul, E.v, E.z, v_sc, v_x2]; congr 1 <;> kr
    rw [← this]; simp only [E.v, v_ap, sem, List.map_append]; rfl) p c
theorem v_mul (x y : E) : (x * y).v ρ = emul (x.v ρ) (y.v ρ) := (v_dot ..).trans (by show eadd (0#64, 0#64) _ = _; simp [eadd])
theorem v_sqs (w) : (sqs w).map (·.v ρ) = w.map fun x => kmul (x.v ρ) (x.v ρ) := by
  conv_rhs => rw [← cut_flat (n := 3) (by omega) w, List.map_flatten, ← List.flatMap_def]
  rw [sqs, List.map_flatMap]; refine List.flatMap_congr fun g m => ?_
  have l : g.length ≤ 3 := by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact List.length_take_le ..
  have e : (pack g * pack g).v ρ = fadd T.zero (fmul ((pack g).v ρ) ((pack g).v ρ)) := v_fdot ..
  have a := congrArg T.c0 e; have b := congrArg T.c1 e; have c := congrArg T.c2 e
  generalize pack g * pack g = o at *; simp only [F.v, zero_fadd, fmul] at a b c
  match g, l with
  | [], _ => rfl
  | [_], _ | [_, _], _ | [_, _, _], _ =>
    simp only [pack, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, v_cs] at a b c
    simp only [List.length, List.take, List.map, v_x2, a, b, c, List.cons.injEq, and_true]; and_intros <;> kr
/-- x^(2^n) -/
def esq (n : Nat) (x : K × K) : K × K := n.repeat (fun x => emul x x) x
theorem esq_lin (a b : K) : ∀ n, esq n (a, b) = (sq n a ^^^ kmul (sq n b) (esq n (0, 1)).1, kmul (sq n b) (esq n (0, 1)).2)
  | 0 => by simp [esq, sq, Nat.repeat]
  | n + 1 => by
    show emul (esq n _) (esq n _) = (kmul (sq n a) (sq n a) ^^^ kmul (kmul (sq n b) (sq n b)) (emul (esq n _) (esq n _)).1, kmul (kmul (sq n b) (sq n b)) (emul (esq n _) (esq n _)).2)
    rw [esq_lin a b n]; simp only [emul]; congr 1 <;> kr
theorem rep_mod {f : α → α} {x p} (h : p.repeat f x = x) : ∀ n : Nat, (n % p).repeat f x = n.repeat f x := fun n => by
  have a : ∀ m n : Nat, (m + n).repeat f x = n.repeat f (m.repeat f x) := fun m n => by induction n <;> simp_all [Nat.repeat, ← Nat.add_assoc]
  have b : ∀ k : Nat, (p * k).repeat f x = x := fun k => by induction k with | zero => rfl | succ k ih => rw [Nat.mul_succ, a, ih, h]
  conv_rhs => rw [← Nat.div_add_mod n p, a, b]
theorem sq_mod (n a) : sq (n % 64) a = sq n a := rep_mod (iK_inj (by
  have : ∀ n, iK (sq n a) = iK a ^ 2 ^ n := fun n => by induction n with | zero => simp [sq, Nat.repeat] | succ n ih => rw [pow_succ, pow_mul, ← ih, pow_two, ← iK_mul]; rfl
  exact (this 64).trans (K_frob _))) n
theorem zs_eq (n) : zs[n % 128]! = esq n (0, 1) := by
  rw [esq, ← rep_mod (p := 128) (by decide +kernel)]
  have : ∀ k < 128, zs[k]? = some (esq k (0, 1)) := fun k h => by
    rw [zs, List.getElem?_toArray]
    induction k with
    | zero => exact List.getElem?_scanl_zero
    | succ k ih =>
      rw [List.getElem?_succ_scanl, ih (by omega), List.getElem?_range (by omega)]
      show some _ = some (emul _ _); simp only [emul, sq, Nat.repeat, esq]; congr 2; kr
  rw [getElem!_def, this _ (Nat.mod_lt _ (by omega))]; rfl
/-- cj n on words squared n (mod 64) times is Frobenius^n -/
theorem v_cj {x : E} {a b n} (h : x.v ρ = (sq (n % 64) a, sq (n % 64) b)) : (x.cj n).v ρ = esq n (a, b) := by
  rw [esq_lin, ← sq_mod n a, ← sq_mod n b, ← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]; simp only [E.v, E.cj, v_x2, v_sc, zs_eq]
theorem v_frob (n x) : (frob n x).map (·.v ρ) = x.map fun a => esq n (a.v ρ) := by
  have s : ∀ (n : Nat) w, (n.repeat sqs w).map (·.v ρ) = w.map fun t => sq n (t.v ρ) := fun n w => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, v_sqs, show ∀ l : List Tm, l.map (fun x => kmul (x.v ρ) (x.v ρ)) = (l.map (·.v ρ)).map fun a => kmul a a from fun _ => by rw [List.map_map]; rfl, ih, List.map_map]; rfl
  have s := s n (x.flatMap E.l); rw [frob]; generalize n.repeat sqs _ = w at s
  induction x generalizing w with
  | nil => cases List.map_eq_nil_iff.1 s; rfl
  | cons a x ih => match w, s with
    | [_], s => exact nomatch (List.cons.inj s).2
    | p :: q :: w, s =>
      obtain ⟨u, s⟩ := List.cons.inj s; obtain ⟨v, t⟩ := List.cons.inj s
      rw [show es (p :: q :: w) = ⟨p, q⟩ :: es w from by
        simp only [es, cut, R, List.length_cons, show (w.length + 1 + 1 + 2 - 1) / 2 = (w.length + 2 - 1) / 2 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl]
      exact congrArg₂ List.cons (v_cj (x := ⟨p, q⟩) (a := a.a.v ρ) (b := a.b.v ρ) (n := n) (Prod.ext (u.trans (sq_mod ..).symm) (v.trans (sq_mod ..).symm))) (ih w t)
/-- the table of eq(r, .), low variable first -/
theorem v_eqs (x : E) (r) : (eqs (x :: r)).map (·.v ρ) = (x :: r).foldl (fun t y => t.map (fun a => emul a (eadd (y.v ρ) (1, 0))) ++ t.map (emul · (y.v ρ))) [(1, 0)] := by
  have S : ∀ (t : List E) (y z : E), ((t.map (· * y)).foldl (· + ·) z).v ρ = eadd (z.v ρ) (emul ((t.map (·.v ρ)).foldr eadd (0, 0)) (y.v ρ)) := fun t y => by
    induction t with
    | nil => intro z; simp [eadd, emul]
    | cons a t ih => intro z; rw [List.map_cons, List.foldl_cons, ih, v_add, v_mul]; simp only [List.map_cons, List.foldr_cons, eadd, emul]; congr 1 <;> kr
  have A : ∀ (s t : List (K × K)), (s ++ t).foldr eadd (0, 0) = eadd (s.foldr eadd (0, 0)) (t.foldr eadd (0, 0)) := fun s t => by
    induction s with
    | nil => simp [eadd]
    | cons a s ih => simp only [List.cons_append, List.foldr_cons, ih]; simp [eadd, BitVec.xor_assoc]
  have B : ∀ (y) (t : List (K × K)), eadd ((t.map fun a => emul a (eadd y (1, 0))).foldr eadd (0, 0)) ((t.map (emul · y)).foldr eadd (0, 0)) = t.foldr eadd (0, 0) := fun y t => by
    induction t with
    | nil => simp [eadd]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, ← ih]; simp only [eadd, emul]; congr 1 <;> kr
  have : ∀ (t : List E), (t.map (·.v ρ)).foldr eadd (0, 0) = (1, 0) → (r.foldl (fun t x => let p := t.dropLast.map (· * x); let p := p ++ [if t.length ≤ 4 then p.foldl (· + ·) x else t.getLast! * x]
      t.zipWith (· + ·) p ++ p) t).map (·.v ρ) = r.foldl (fun t y => t.map (fun a => emul a (eadd (y.v ρ) (1, 0))) ++ t.map (emul · (y.v ρ))) (t.map (·.v ρ)) := by
    induction r with
    | nil => exact fun _ _ => rfl
    | cons y r ih =>
      intro t h; obtain rfl | ⟨t, l, rfl⟩ := t.eq_nil_or_concat; · cases h
      rw [List.concat_eq_append] at *
      have e : (t.map (· * y) ++ [if (t ++ [l]).length ≤ 4 then (t.map (· * y)).foldl (· + ·) y else (t ++ [l]).getLast! * y]).map (·.v ρ) = ((t ++ [l]).map (·.v ρ)).map (emul · (y.v ρ)) := by
        simp only [List.map_append, List.map_map, Function.comp_def, v_mul, List.map_cons, List.map_nil]; congr 2; split
        · rw [List.map_append, A] at h; rw [S]; generalize List.foldr eadd _ _ = s at h ⊢
          have h1 := congrArg iK (Prod.mk.inj h).1; have h2 := congrArg iK (Prod.mk.inj h).2
          simp only [List.map, List.foldr, eadd, emul, iK_xor, iK_zero, iK_one, BitVec.ofNat_eq_ofNat] at h1 h2 ⊢; congr 1 <;> kr
        · rw [v_mul]; simp
      have z : ∀ (t p : List E), p.map (·.v ρ) = (t.map (·.v ρ)).map (emul · (y.v ρ)) → (t.zipWith (· + ·) p).map (·.v ρ) = (t.map (·.v ρ)).map fun a => emul a (eadd (y.v ρ) (1, 0)) := fun t => by
        induction t with
        | nil => exact fun _ _ => rfl
        | cons a t ih =>
          rintro (_ | ⟨b, p⟩) k; cases k
          simp only [List.map_cons, List.cons.injEq, List.zipWith_cons_cons, v_add] at k ⊢; refine ⟨?_, ih p k.2⟩; rw [k.1]; simp only [eadd, emul]; congr 1 <;> kr
      simp only [List.foldl_cons, List.dropLast_concat]
      rw [ih _ (by rw [List.map_append, z _ _ e, e, A, B, h]), List.map_append, z _ _ e, e]
  have o : (1 : E).v ρ = (1#64, 0#64) := rfl
  refine (this _ ?_).trans (congrArg (r.foldl _) ?_) <;> simp [v_add, o, eadd, emul, BitVec.xor_assoc, BitVec.xor_comm (x.v ρ).1]
#print axioms v_frob
#print axioms v_eqs
#print axioms v_dot
#print axioms v_sqs
end CompiledCircuits.SignatureRow
