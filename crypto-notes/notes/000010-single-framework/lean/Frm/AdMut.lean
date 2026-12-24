import Frm.AdWallMain
namespace Frm.Ad.Mut
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Q D σ ρ α X Y : Type}

/-- All calls of the program are in ok. -/
def Only (ok : Q → Prop) : Prog Q D α → Prop
  | .ret _ => True
  | .ask q k => ok q ∧ ∀ a, Only ok (k a)
  | .coin _ k => ∀ b, Only ok (k b)
theorem Only.all (T : Prog Q D α) : Only (fun _ => True) T := by
  induction T with
  | ret => trivial
  | ask q k ih => exact ⟨trivial, ih⟩
  | coin d k ih => exact ih
theorem Only.bind {ok : Q → Prop} {β : Type} {T : Prog Q D α} {f : α → Prog Q D β} (h : Only ok T) (hf : ∀ x, Only ok (f x)) :
    Only ok (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem run_emb {st : Step σ Q D} {st' : Step ρ Q D} (e : ρ → σ) (ok : Q → Prop) (I : ρ → Prop)
    (h : ∀ s q, I s → ok q → (∀ G, (st (e s) q).E G = (st' s q).E fun r => G (r.1, e r.2)) ∧ ∀ r, (st' s q).Supp r → I r.2)
    {T : Prog Q D α} (hT : Only ok T) : ∀ s, I s → ∀ G, (T.run st (e s)).E G = (T.run st' s).E fun r => G (r.1, e r.2) := by
  induction T with
  | ret x => intro s _ G; simp only [E_ret]
  | coin d k ih => intro s i G; simp only [E_coin]; exact E_congr _ fun b => ih b (hT b) s i G
  | ask q k ih =>
    intro s i G; simp only [E_ask]; rw [(h s q i hT.1).1]
    exact E_congr_supp fun r hr => ih _ (hT.2 _) _ ((h s q i hT.1).2 r hr) G
theorem run_keeps {st : Step σ Q D} (ok : Q → Prop) (I : σ → Prop) (h : ∀ s q, I s → ok q → ∀ r, (st s q).Supp r → I r.2)
    {T : Prog Q D α} (hT : Only ok T) : ∀ s, I s → ∀ r, (T.run st s).Supp r → I r.2 := by
  induction T with
  | ret x => intro s i r hr; rw [supp_pure hr]; exact i
  | coin d k ih => intro s i r hr; obtain ⟨b, _, hb⟩ := supp_bind hr; exact ih b (hT b) s i r hb
  | ask q k ih => intro s i r hr; obtain ⟨b, m, hb⟩ := supp_bind hr; exact ih _ (hT.2 _) _ (h s q i hT.1 b m) r hb
/-- No value of φ has probability above ε. -/
def Spread (μ : Dist X) (φ : X → Y) (ε : Rat) : Prop := 0 ≤ ε ∧ ∀ y, μ.Pr (fun x => decide (y = φ x)) ≤ ε
theorem spread_unif {xs : List X} (hn : xs.Nodup) {φ : X → Y} (inj : ∀ a b, φ a = φ b → a = b) :
    Spread (unif xs) φ (xs.length : Rat)⁻¹ := by
  have nn : (0 : Rat) ≤ (xs.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  refine ⟨nn, fun y => ?_⟩
  have cnt : ∀ l : List X, l.Nodup → lsum l (fun a => ind (decide (y = φ a))) ≤ 1 := fun l hl => by
    induction l with
    | nil => simp [lsum]
    | cons a l ih =>
      rw [lsum_cons]
      by_cases c : y = φ a
      · have : lsum l (fun b => ind (decide (y = φ b))) = lsum l fun _ => 0 := lsum_congr fun b hb => by
          rw [decide_eq_false fun x => (List.nodup_cons.1 hl).1 (inj a b (c.symm.trans x) ▸ hb)]; rfl
        rw [this, lsum_zero]; have := ind_le_one (decide (y = φ a)); grind
      · rw [decide_eq_false c]; have := ih (List.nodup_cons.1 hl).2; simp only [ind] at this ⊢; grind
  unfold Pr; rw [E_unif]
  have := Rat.mul_le_mul_of_nonneg_left (cnt xs hn) nn
  rwa [Rat.mul_one] at this
theorem Spread.guess {μ : Dist X} {φ : X → Y} {ε : Rat} (h : Spread μ φ ε) (d : Dist α) (g : α → Y) :
    μ.E (fun x => d.E fun a => ind (decide (g a = φ x))) ≤ ε := by
  rw [E_comm]; exact E_le_const _ h.1 fun a _ => h.2 (g a)
/-- Make the calls in turn and collect the answers. -/
def each {ι : Type} (q : ι → Q) : List ι → Prog Q D (List (ι × D))
  | [] => .ret []
  | i :: l => .ask (q i) fun a => (each q l).map ((i, a) :: ·)
theorem each_only {ι : Type} {ok : Q → Prop} {q : ι → Q} (h : ∀ i, ok (q i)) : ∀ l, Only ok (each (D := D) q l)
  | [] => trivial
  | i :: l => ⟨h i, fun _ => (each_only h l).bind fun _ => trivial⟩
/-- Calls that the system answers by a and that move its state along u. -/
theorem E_each {ι : Type} {st : Step σ Q D} {q : ι → Q} (a : ι → D) (u : List ι → σ) (I : List ι → List ι → Prop)
    (h : ∀ i l p, I (i :: l) p → I l (i :: p) ∧ ∀ G, (st (u p) (q i)).E G = G (a i, u (i :: p))) :
    ∀ l p, I l p → ∀ G, ((each q l).run st (u p)).E G = G (l.map fun i => (i, a i), u (l.reverse ++ p))
  | [], p, _, G => E_ret _ _ _ _
  | i :: l, p, k, G => by
    rw [each, E_ask, (h i l p k).2, E_run_map, E_each a u I h l _ (h i l p k).1]; simp
theorem at_map {ι : Type} (a : ι → D) {l : List ι} {i : ι} (h : i ∈ l) : Lss.lookup (l.map fun i => (i, a i)) i = some (a i) := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases e : j = i
    · subst e; simp [Lss.lookup]
    · have := ih ((List.mem_cons.1 h).resolve_left fun x => e x.symm)
      simp only [Lss.lookup] at this; simp [Lss.lookup, e]; simpa using this

end Frm.Ad.Mut
