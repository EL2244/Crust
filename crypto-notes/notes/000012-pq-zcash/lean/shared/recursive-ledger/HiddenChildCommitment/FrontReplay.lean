import HiddenChildCommitment.PlainReplay
/-! Replay of the front on the list of (message, coin): no tree is left. -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical Finset IP KeccakLincheck OracleLayers Lay IndexMaps
open TowerProofs.CellExtract
variable {E α β τ : Type} [Field E] [Fintype E] [CharP E 2] (co : List K → E) (t : Text) (σ : ℕ → K)
abbrev Rv (E : Type) := List K × E
inductive Rs : List Sp → List (Rv E) → List Sp → Prop
  | nil {l} : Rs l [] l
  | cons {l m s r ρ l'} : nxt t σ l [] = some (m, s, r) → s.cm = 0 → s.ix = [] → Rs r ρ l' → Rs l ((m, cw co σ s) :: ρ) l'
def rV (st : List E → τ → List K → E → τ) (ρ : List (Rv E)) (a : List E × τ) : List E × τ := ρ.foldl (fun a x => (a.1 ++ [x.2], st a.1 a.2 x.1 x.2)) a
variable (Y : E) (dE : List K → ℕ → E)
def rndV (d : ℕ) (c : List E) (ρ : List (Rv E)) (v : E) := rV (fun rs v m x => v + ∑ i ∈ range d, (x ^ (i + 1) + c.getD rs.length 0) * dE m i) ρ ([], v)
/-- rounds of a layer: instance bits, the seven E_3, the E_6, the five values -/
abbrev Ly (E : Type) := List (Rv E) × List (Rv E) × Rv E × Rv E
def layV (k : ℕ) (y : Ly E) (a : List E × (St E → E) × E) : List E × (St E → E) × E := let r := rndV dE 2 a.1 y.1 a.2.2; let s := rndV dE 3 (List.replicate 7 Y) y.2.1 r.2
  let h := y.2.2.1.1; let t := y.2.2.1.2; let m := y.2.2.2.1; let c := y.2.2.2.2; let T := chiT (dE m) ((∑ z ∈ range 64, rcb k z * (zl s.1 (z % 8) * zh s.1 (z / 8))) * ey Y s.1 t 0)
  (r.1, back c (ey Y s.1 t) (zl s.1) (zh s.1), ∑ x ∈ range 5, c ^ (x + 1) * dE m x + (s.2 + ∑ i ∈ range 6, (t ^ (i + 1) + (1 + Y ^ (i + 1))) * dE h i +
    a.2.1 fun j z => T (j % 5) * (ey Y s.1 t (j / 5) * iw Y (j / 5 < 3)) * (zl s.1 (z % 8) * i8 Y (z % 8) * (zh s.1 (z / 8) * i8 Y (z / 8)))))
def laysV (rc : ℕ → ℕ) : List (Ly E) → List E × (St E → E) × E → List E × (St E → E) × E
  | [], a => a
  | y :: l, a => laysV rc l (layV Y dE (rc l.length) y a)
def erV (c : List E) (ρ : List (Rv E)) (v : E) : E := (c.zip ρ).foldl (fun v q => v + (q.2.2 + q.1) * dE q.2.1 0 + (q.2.2 * q.2.2 + q.1) * dE q.2.1 1) v
variable (R : Rl E (List K)) (x : List K) (p : E) (ti : List (Rv E)) (ab : Rv E) (ly : List (Ly E)) (li : List (Rv E))
def tiV : E × List E × E × E := (p, ti.map (·.2), ab.2, erV dE (kr p R.o ++ R.rz ++ kr (p ^ 2 ^ R.o) 8) ti (R.be x * eqT (kr (p ^ 2 ^ R.o) 8) 47) + dE ab.1 0 * (dE ab.1 1 + ab.2) + ab.2 * ab.2 * dE ab.1 1)
def lyV := let a := tiV dE R x p ti ab
  laysV R.Y dE (fun k => KeccakPerm.RC.getD (24 - R.nr + k) 0) ly (pick 0 (a.2.1.take R.o ++ (a.2.1.drop (R.o + 6)).take 4) R.σ, dt (R.U0 a), a.2.2.2 + a.2.2.1 ^ 2 * mle (a.2.1.drop (R.o + 6)) fun q => R.t3 a (R.P x · q))
variable {co t σ Y dE R x p ti ab ly li} {l l' : List Sp}
set_option quotPrecheck false in
local notation "ch" => fun c : Cell => some (co (Rows.Out.hi (c 0)).l)
theorem Pl.bind {p : IP (List K) Cell α} {f : α → IP (List K) Cell β} {a b u} (h : Pl co t σ p l u a) (k : Pl co t σ (f a) u l' b) : Pl co t σ (p.bind f) l l' b := by
  induction h with | ret => exact k | @rnd _ g _ _ _ _ _ _ e c x _ ih => exact .rnd (k := fun m y => (g m y).bind f) e c x (ih k)
theorem Rs.app {a b} (h : Rs co t σ l (a ++ b) l') : ∃ u, Rs co t σ l a u ∧ Rs co t σ u b l' := by
  induction a generalizing l with | nil => exact ⟨_, .nil, h⟩ | cons _ _ ih => cases h with | cons e c x h => exact (ih h).imp fun _ y => ⟨.cons e c x y.1, y.2⟩
theorem Rs.rounds {ρ n st k} (h : Rs co t σ l ρ l') (e : ρ.length = k) (a : List E × τ) : Pl co t σ (rounds ch n st k a.1 a.2) l l' (rV st ρ a) := by
  subst e; induction h generalizing a with | nil => exact .ret | cons e c x _ ih => exact .rnd e c x (ih (_, _))
theorem rV_fst (st : List E → τ → List K → E → τ) : ∀ ρ a, (rV st ρ a).1 = a.1 ++ ρ.map (·.2) | [], _ => by simp [rV] | _ :: ρ, _ => (rV_fst st ρ _).trans (by simp)
theorem Rs.er {ρ} (h : Rs co t σ l ρ l') : ∀ c x v, c.length = ρ.length → Pl co t σ (er dE ch c x v) l l' (x ++ ρ.map (·.2), erV dE c ρ v) := by
  induction h with
  | nil => rintro (_ | _) _ _ ⟨⟩; simpa using .ret
  | cons e c x _ ih => rintro (_ | _) _ _ n; cases n; exact .rnd e c x (by rw [List.map_cons, ← List.singleton_append (l := List.map _ _), ← List.append_assoc]; exact ih _ _ _ (Nat.succ.inj n))
theorem Rs.lays {rc n} : ∀ {ly : List (Ly E)} {l a}, Rs co t σ l (ly.flatMap fun y => y.1 ++ (y.2.1 ++ [y.2.2.1, y.2.2.2])) l' → (∀ y ∈ ly, y.1.length = n ∧ y.2.1.length = 7) → a.1.length = n → Pl co t σ (layers Y dE ch rc ly.length a) l l' (laysV Y dE rc ly a)
  | [], _, _, h, _, _ => by cases h; exact .ret
  | ⟨r, s, _, _⟩ :: ly, _, a, h, k, e => by
    obtain ⟨_, h, h4⟩ := Rs.app h; obtain ⟨_, h1, h⟩ := h.app; obtain ⟨_, h2, h3⟩ := h.app; have c := k _ (.head _); dsimp only at c h1 h2 h3
    refine .bind (.bind (h1.rounds (c.1.trans e.symm) ([], _)) (.bind (h2.rounds c.2 ([], _)) ?_)) (h4.lays (fun _ m => k _ (.tail _ m)) (by rw [layV, rndV, rV_fst]; simpa using c.1))
    cases h3 with | cons e1 c1 x1 h => cases h with | cons e2 c2 x2 h => cases h; exact .rnd e1 c1 x1 (.rnd e2 c2 x2 .ret)
/-- the port fills the steps u, s0; s1 ends the tops of tree 0 -/
theorem rn_V {tp : List K → (ℕ → E) → (ℕ → E) → E → IOP (List K) Cell (List K) Unit} {φ u s0 m s1 l1} (n : R.Num) (a : ∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) (b : s0.hi = true ∧ s0.cm = 0 ∧ s0.ix = [] ∧ s0.b = t.mb) (hx : x = (u ++ [s0]).flatMap (mw σ)) (c : nxt t σ l1 [] = some (m, s1, l) ∧ s1.cm ≠ 0 ∧ s1.ix = [] ∧ p = cw co σ s1)
    (h : Rs co t σ l (ti ++ ab :: ((ly.flatMap fun y => y.1 ++ (y.2.1 ++ [y.2.2.1, y.2.2.2])) ++ li)) l') (e : ti.length = R.o + 6 + 8 ∧ ly.length = R.nr ∧ li.length = 15 ∧ ∀ y ∈ ly, y.1.length = R.o + 4 ∧ y.2.1.length = 7) (p0 : p ≠ 0 ∧ p ≠ 1) :
    let b := lyV dE R x p ti ab ly; let q := pick 0 b.1 R.σ'; let z := (li.map (·.2)).reverse; let y := pick 0 (z.drop 5 ++ q.take R.o) R.κ
    eqT y 0 ≠ 0 → Rn t σ φ l' (σ (256 * t.mb + 168 + t.mi)) [] ((tp x (fun i => mle z (R.om (tiV dE R x p ti ab) (q.drop R.o) b.2.1) * eqT y 0 * eqT (z.take 5) i) (fun i => eqT y i / eqT y 0)
      (rV (fun _ v m r => quad v (dE m 0) (dE m 1) r) li ([], b.2.2)).2).bind fun _ => .ret x) → Rn t σ φ (u ++ s0 :: l1) 0 [] (R.V dE ch tp) := fun y0 k => by
  have : ∀ u μ w, (∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) → x = w ++ (u ++ [s0]).flatMap (mw σ) → Rn t σ φ (u ++ s0 :: l1) μ w (R.V dE ch tp) := fun u => by
    induction u with
    | cons s u ih => exact fun μ w a e => by have := a s (.head _); rw [List.cons_append, Rn, if_neg (by simp [this])]; exact ⟨this.2.1, this.2.2, ih _ _ (fun _ m => a _ (.tail _ m)) (by simpa [mw] using e)⟩
    | nil =>
      intro μ w _ z; rw [List.nil_append, Rn, if_pos b.1, nx, if_pos b.2.2.2, b.2.1, show w ++ _ = x by simpa [mw] using z.symm, b.2.2.2]
      refine ⟨_, .snd .coin, fun _ _ => ?_⟩
      simp only [pos, b.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, if_true]
      refine rn_nxt ⟨_, by rw [decide_eq_true c.2.1]; exact .com (.snd .coin), fun y s => ?_⟩ _ _ c.1
      simp only [pos, c.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, s.2.1, show co _ = p from c.2.2.2.symm, IP.check, if_pos p0]
      obtain ⟨_, h1, h⟩ := h.app; obtain ⟨ma, ca⟩ := ab
      cases h with | cons e1 c1 x1 h =>
      obtain ⟨_, h2, h3⟩ := h.app
      have h2 := fun rc a => Rs.lays (Y := R.Y) (dE := dE) (rc := rc) (a := a) h2 e.2.2.2; rw [e.2.1] at h2
      refine Pl.rn (co := co) (a := (_, _, _)) (f := fun e : (ℕ → E) × (ℕ → E) × E => (tp x e.1 e.2.1 e.2.2).bind fun _ => .ret x) ?_ k
      refine (.bind (.bind (h1.er (kr p R.o ++ R.rz ++ kr (p ^ 2 ^ R.o) 8) [] _ (by simp [kr_len, n.2.1, e.1, add_assoc])) (.rnd e1 c1 x1 .ret)) (.bind (h2 _ _ ((List.length_map _).trans n.2.2.2.1)) (.bind (h3.rounds e.2.2.1 ([], _)) ?_)))
      simp only [rV_fst, List.nil_append]; split; exacts [.ret, absurd y0 ‹_›]
  exact this u _ _ a hx
#print axioms rn_V
end CompiledCircuits.IndexedVerifierText
