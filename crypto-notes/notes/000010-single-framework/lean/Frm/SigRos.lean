import Frm.SigFirst
import Frm.SigPrime
import Frm.ConRushInst
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

abbrev GP (X Y In HX HY α : Type) := Prog (Pre.GQ In HX) (Pre.GA Y X HY) α
def askH (z : HX) : GP X Y In HX HY K := .ask (.inl z) fun a => match a with | .inl h => .ret (S.chal h) | _ => Prog.fail
/-- Fetch the commitments of the slots l, each with its challenges for the two messages. -/
noncomputable def fetch (y : Y) (m : Bool → In) : List Nat → GP X Y In HX HY (Nat → Y × (Bool → K))
  | [] => .ret fun _ => (0, fun _ => 0)
  | a :: l => .ask (.inr (.inl a)) fun o => match o with
    | .inr (.inl (some r)) => (askH S (S.enc y r (m false))).bind fun c₀ => (askH S (S.enc y r (m true))).bind fun c₁ =>
        (fetch y m l).map fun f => put f a (r, fun b => if b then c₁ else c₀)
    | _ => Prog.fail
/-- Ask for the responses, and add them with the weights ρ. -/
def gather (m : Nat → In) (ρ : Nat → K) : List Nat → GP X Y In HX HY X
  | [] => .ret 0
  | a :: l => .ask (.inr (.inr (a, m a))) fun o => match o with
    | .inr (.inr (some z)) => (gather m ρ l).map fun u => smul (ρ a) z + u
    | _ => Prog.fail
/-- **The ROS adversary** of Benhamouda, Lepoint, Loss, Orrù and Raykova: the digits choose the message of each slot. -/
noncomputable def ros (m : Bool → In) (m' : In) (l : List Nat) (w : Nat → K) (dig : K → Nat → Bool) :
    Pub Pt Y → GP X Y In HX HY (In × Y × X)
  | .key y => (fetch S y m l).bind fun f =>
    let ρ a := w a * ((f a).2 true - (f a).2 false)⁻¹
    (askH S (S.enc y (msum K l fun a => smul (ρ a) (f a).1) m')).bind fun e =>
      (gather (fun a => m (dig (e - ksum l fun a => ρ a * (f a).2 false) a)) ρ l).map fun z => (m', msum K l fun a => smul (ρ a) (f a).1, z)
  | _ => Prog.fail

section run
variable (uY : List HY) (x : X)
abbrev RosSt (X Y In HX HY : Type) := ((Nat → Option (Y × X)) × List Nat × List In) × Table HX HY
noncomputable def rosS : Skel.Step (RosSt X Y In HX HY) (Pre.GQ In HX) (Pre.GA Y X HY) := wrap (Pre.oracles (S.shown (Pt := Pt)) x) (lazy uY)
theorem ros_hash (c τ z) (G : K × RosSt X Y In HX HY → Rat) : ((askH S z).run (rosS (Pt := Pt) S uY x) (c, τ)).E G =
    (lazy uY τ z).E fun r => G (S.chal r.1, (c, r.2)) := by
  simp only [askH, rosS, E_ask, E_wrap, Pre.oracles, E_run_map, E_call, E_ret]
theorem ros_pre {c : Nat → Option (Y × X)} {a} (h : c a = none) (u τ G) : (rosS (Pt := Pt) S uY x ((c, u), τ) (.inr (.inl a))).E G =
    (unif S.uX).E fun k => G (.inr (.inl (some (S.φ k))), ((put c a (some (S.φ k, k)), u), τ)) := by
  simp only [rosS, E_wrap, Pre.oracles, h, if_true, E_coin, E_ret, Sigma.shown, E_map]
theorem ros_fin {c : Nat → Option (Y × X)} {a k us m τ y} (h : c a = some (S.φ k, k)) (hu : a ∉ us)
    (e : look τ (S.enc (S.φ x) (S.φ k) m) = some y) (ms G) : (rosS (Pt := Pt) S uY x ((c, us, ms), τ) (.inr (.inr (a, m)))).E G =
    G (.inr (.inr (some (k + smul (S.chal y) x))), ((c, a :: us, m :: ms), τ)) := by
  simp only [rosS, E_wrap, Pre.oracles, h, hu, not_false_eq_true, if_true, E_run_map, Sigma.shown, E_ask, E_ret, E_lazy_some e]

theorem sure_gather (m : Nat → In) (ρ : Nat → K) {l : List Nat} (hn : l.Nodup) {c us ms τ} (n : Nat → X) (y : Nat → HY)
    (e : ∀ a ∈ l, c a = some (S.φ (n a), n a) ∧ a ∉ us ∧ look τ (S.enc (S.φ x) (S.φ (n a)) (m a)) = some (y a)) :
    Con.Always (rosS (Pt := Pt) S uY x) (gather m ρ l) ((c, us, ms), τ) fun z t => t.2 = τ ∧ (∀ v ∈ t.1.2.2, v ∈ ms ∨ ∃ a, v = m a) ∧
      z = msum K l fun a => smul (ρ a) (n a + smul (S.chal (y a)) x) := by
  induction l generalizing us ms with
  | nil => exact .ret ⟨rfl, fun _ h => .inl h, rfl⟩
  | cons a l ih =>
    have hn := List.nodup_cons.1 hn
    obtain ⟨e1, e2, e3⟩ := e a List.mem_cons_self
    intro G hG
    rw [gather, E_ask, ros_fin S uY x e1 e2 e3]
    refine (ih hn.2 fun b hb => ?_).map ?_ G hG
    · obtain ⟨f1, f2, f3⟩ := e b (List.mem_cons_of_mem _ hb)
      exact ⟨f1, fun v => (List.mem_cons.1 v).elim (fun v => hn.1 (v ▸ hb)) f2, f3⟩
    · rintro z t ⟨h1, h2, rfl⟩
      exact ⟨h1, fun v hv => (h2 v hv).elim (fun w => (List.mem_cons.1 w).elim (fun w => .inr ⟨a, w⟩) .inl) .inr, rfl⟩

variable (m : Bool → In)
/-- H has values y at the commitment r for both messages, with different challenges. -/
def Both (τ : Table HX HY) (r : Y) (y : Bool → HY) : Prop :=
  (∀ b, look τ (S.enc (S.φ x) r (m b)) = some (y b)) ∧ S.chal (y true) ≠ S.chal (y false)
def Paired (τ : Table HX HY) : Prop := ∀ r, (∀ b, look τ (S.enc (S.φ x) r (m b)) = none) ∨ ∃ y, Both S x m τ r y
theorem likely_fetch {κ : Rat} (hκ : ∀ c, (unif uY).Pr (fun y => decide (S.chal y = c)) ≤ κ) (hX : S.uX ≠ []) (hY : uY ≠ [])
    (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') (hm : m false ≠ m true) {l : List Nat} (hn : l.Nodup) {c u τ}
    (hc : ∀ a ∈ l, c a = none) (hτ : Paired S x m τ) (G) (h0 : ∀ r, 0 ≤ G r)
    (hG : ∀ f c' τ', (∀ a, a ∉ l → c' a = c a) → (∀ z y, look τ z = some y → look τ' z = some y) →
      (∀ a ∈ l, ∃ k y, c' a = some (S.φ k, k) ∧ f a = (S.φ k, fun b => S.chal (y b)) ∧ Both S x m τ' (S.φ k) y) → 1 ≤ G (f, ((c', u), τ'))) :
    1 - l.length * κ ≤ ((fetch S (S.φ x) m l).run (rosS (Pt := Pt) S uY x) ((c, u), τ)).E G := by
  have k0 : 0 ≤ κ := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hκ 0)
  have flat : ∀ {β : Type} {u : List β} (_ : u ≠ []) {v : Rat} {f : β → Rat}, (∀ b, v ≤ f b) → v ≤ (unif u).E f := fun h v f hf =>
    Rat.le_trans (le_of_eq' (by rw [E_const, mass_unif h, Rat.one_mul])) (E_mono _ hf)
  induction l generalizing c τ G with
  | nil => rw [fetch, E_ret]; have := hG (fun _ => (0, fun _ => 0)) c τ (fun _ _ => rfl) (fun _ _ h => h) nofun; simp only [List.length_nil, Rat.natCast_ofNat]; grind
  | cons a l ih =>
    have hn := List.nodup_cons.1 hn
    have lk : (0 : Rat) ≤ l.length * κ := Rat.mul_nonneg Rat.natCast_nonneg k0
    rw [fetch, E_ask, ros_pre S uY x (hc a List.mem_cons_self), List.length_cons, Rat.natCast_add]
    refine flat hX fun k => ?_
    have next : ∀ τ₁ y, Both S x m τ₁ (S.φ k) y → Paired S x m τ₁ → (∀ z y, look τ z = some y → look τ₁ z = some y) →
        1 - l.length * κ ≤ (((fetch S (S.φ x) m l).map fun f => put f a (S.φ k, fun b => if b then S.chal (y true) else S.chal (y false))).run
          (rosS (Pt := Pt) S uY x) ((put c a (some (S.φ k, k)), u), τ₁)).E G := fun τ₁ y b p ex => by
      rw [E_run_map]
      refine ih hn.2 (fun b hb => (put_ne _ _ fun (e : b = a) => hn.1 (e ▸ hb)).trans (hc b (List.mem_cons_of_mem _ hb))) p _
        (fun _ => h0 _) fun f c' τ' h1 h2 h3 => hG _ _ _ (fun b hb => (h1 b fun v => hb (List.mem_cons_of_mem _ v)).trans
          (put_ne _ _ fun (e : b = a) => hb (e ▸ List.mem_cons_self))) (fun z y v => h2 _ _ (ex _ _ v)) fun d hd => ?_
      by_cases e : d = a
      · subst e
        exact ⟨k, y, (h1 d hn.1).trans (put_self _ _ _), (put_self _ _ _).trans (congrArg _ (funext fun b => by cases b <;> rfl)),
          fun i => h2 _ _ (b.1 i), b.2⟩
      · rw [put_ne _ _ e]; exact h3 d ((List.mem_cons.1 hd).resolve_left e)
    dsimp only
    rw [E_run_bind, ros_hash]
    rcases hτ (S.φ k) with fr | ⟨y, b⟩
    · have ne : S.enc (S.φ x) (S.φ k) (m false) ≠ S.enc (S.φ x) (S.φ k) (m true) := fun e => hm (he _ _ _ _ _ e).2
      rw [E_lazy_none (fr false)]
      refine flat hY fun y₀ => ?_
      rw [E_run_bind, ros_hash, E_lazy_none (by simp [look, ne, fr true])]
      have a1 := hκ (S.chal y₀)
      refine Rat.le_trans ?_ (E_mono _ (f := fun y₁ => 1 - l.length * κ - ind (decide (S.chal y₁ = S.chal y₀))) fun y₁ => ?_)
      · rw [E_sub, E_const, mass_unif hY]; unfold Pr at a1; grind
      · by_cases g : S.chal y₁ = S.chal y₀
        · refine Rat.le_trans ?_ (E_nonneg _ h0); simp only [g, decide_true, ind_true]; grind
        · have bo : Both S x m ((S.enc (S.φ x) (S.φ k) (m true), y₁) :: (S.enc (S.φ x) (S.φ k) (m false), y₀) :: τ) (S.φ k)
              fun b => if b then y₁ else y₀ := ⟨fun b => by cases b <;> simp [look, ne.symm], g⟩
          have := next _ _ bo (fun r => ?_) fun z y v => ?_
          · simp only [g, decide_false, ind_false]; grind
          · by_cases e : r = S.φ k
            · rw [e]; exact .inr ⟨_, bo⟩
            · have o : ∀ b b', S.enc (S.φ x) (S.φ k) (m b) ≠ S.enc (S.φ x) r (m b') := fun _ _ v => e (he _ _ _ _ _ v).1.symm
              simpa only [Both, look, o, if_false] using hτ r
          · have o : ∀ b, S.enc (S.φ x) (S.φ k) (m b) ≠ z := fun b e => by rw [← e, fr b] at v; cases v
            simp only [look, o, if_false, v]
    · rw [E_lazy_some (b.1 false), E_run_bind, ros_hash, E_lazy_some (b.1 true)]
      have := next τ y b hτ fun _ _ h => h
      grind
end run

theorem digits_sum (l : List Nat) (w : Nat → K) (d : Nat → Bool) (c : Nat → Bool → K) (h : ∀ a ∈ l, c a true ≠ c a false) :
    ksum l (fun a => w a * (c a true - c a false)⁻¹ * c a (d a)) =
      ksum l (fun a => w a * (c a true - c a false)⁻¹ * c a false) + ksum l fun a => if d a then w a else 0 := by
  induction l with
  | nil => simp only [ksum, List.foldr_nil]; grind
  | cons a l ih =>
    have := h a List.mem_cons_self
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [ksum, List.foldr_cons] at ih ⊢; rw [ih]; cases d a <;> simp <;> grind

attribute [local irreducible] Dist.E Prog.run in
/-- **Public commitments need a seed after the input.** If digits write each challenge as a sum of weights on the slots l, the ROS
adversary, which asks only for m false and m true, forges on m' in the game with presignatures, unless two challenges agree. -/
theorem shown_ros {uY : List HY} {κ : Rat} (hκ : ∀ c, (unif uY).Pr (fun y => decide (S.chal y = c)) ≤ κ) (hg : S.gen.mass = 1)
    (hX : S.uX ≠ []) (hY : uY ≠ []) (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') {m : Bool → In} {m' : In}
    (hm : m false ≠ m true) (hm' : ∀ b, m' ≠ m b) {l : List Nat} (hn : l.Nodup) {w : Nat → K} {dig : K → Nat → Bool}
    (hd : ∀ e, ksum l (fun a => if dig e a then w a else 0) = e) :
    1 - l.length * κ ≤ Pre.preEuf (S.shown (Pt := Pt)) S.vf uY (ros S m m' l w dig) := by
  refine Rat.le_trans (le_of_eq' (by rw [E_const, hg, Rat.one_mul])) (E_mono S.gen fun x => ?_)
  unfold Pr
  rw [E_out]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_run_bind]
  let G : In × Y × X → List In → Table HX HY → Rat := fun o l τ =>
    ((if o.1 ∈ l then .ret false else S.vf (Pt := Pt) (.key (S.φ x)) o.1 o.2 : Prog HX HY Bool).run (lazy uY) τ).E fun r => ind (id r.1)
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (Pre.oracles (S.shown (Pt := Pt)) x) _ _ _ _ fun r => G r.1 r.2.1.2.2 r.2.2).symm)
  show _ ≤ ((ros S m m' l w dig (.key (S.φ x) : Pub Pt Y)).run (rosS (Pt := Pt) S uY x) _).E _
  rw [ros, E_run_bind]
  refine likely_fetch S uY x m hκ hX hY he hm hn (fun _ _ => rfl) (fun _ => .inl fun _ => rfl) _
    (fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _) fun f c τ _ _ h => ?_
  have h : ∀ a, ∃ p : X × (Bool → HY), a ∈ l → c a = some (S.φ p.1, p.1) ∧ f a = (S.φ p.1, fun b => S.chal (p.2 b)) ∧
      Both S x m τ (S.φ p.1) p.2 := fun a => by
    by_cases e : a ∈ l
    · obtain ⟨k, y, v⟩ := h a e; exact ⟨(k, y), fun _ => v⟩
    · obtain ⟨y, -⟩ := List.exists_mem_of_ne_nil _ hY; exact ⟨(0, fun _ => y), fun v => absurd v e⟩
  obtain ⟨p, h⟩ := axiomOfChoice h
  dsimp only
  rw [E_run_bind, ros_hash]
  refine Con.one_le (by unfold lazy; split; exact mass_pure _; exact (Unif.map_mass _ _).trans (mass_unif hY)) fun r hr => ?_
  generalize hρ : (fun a => w a * ((f a).2 true - (f a).2 false)⁻¹) = ρ at *
  have hρ' : ∀ a, w a * ((f a).2 true - (f a).2 false)⁻¹ = ρ a := congrFun hρ
  simp only [hρ'] at hr ⊢
  generalize hb : dig (S.chal r.1 - ksum l fun a => ρ a * (f a).2 false) = b
  refine (sure_gather S uY x (fun a => m (b a)) ρ hn (fun a => (p a).1) (fun a => (p a).2 (b a)) fun a ha =>
    ⟨(h a ha).1, List.not_mem_nil, (Con.lazy_keep hr).2 _ _ ((h a ha).2.2.1 _)⟩).map (R' := fun o t => 1 ≤ G o t.1.2.2 t.2) ?_ _ fun _ _ v => v
  rintro z t ⟨h1, h2, rfl⟩
  have ns : m' ∉ t.1.2.2 := fun v => (h2 _ v).elim nofun fun ⟨a, e⟩ => hm' _ e
  have e := digits_sum l w b (fun a => (f a).2) fun a ha => by rw [(h a ha).2.1]; exact (h a ha).2.2.2
  simp only [hρ'] at e
  rw [← hb, hd, hb] at e
  have e' : ksum l (fun a => ρ a * S.chal ((p a).2 (b a))) = S.chal r.1 := by
    rw [show ksum l (fun a => ρ a * S.chal ((p a).2 (b a))) = ksum l fun a => ρ a * (f a).2 (b a) from
      msum_congr (K := K) (M := K) fun a ha => by rw [(h a ha).2.1], e]; grind
  have ok := combine_all S x (l.map fun a => (ρ a, (p a).1, S.chal ((p a).2 (b a))))
  simp only [msum, ksum, List.foldr_map] at ok
  simp only [G, ns, if_false, Sigma.vf, E_ask, E_ret, h1, E_lazy_some (Con.lazy_keep hr).1]
  have ok : S.φ (msum K l fun a => smul (ρ a) ((p a).1 + smul (S.chal ((p a).2 (b a))) x)) =
      (msum K l fun a => smul (ρ a) (f a).1) + smul (S.chal r.1) (S.φ x) := ok.trans (by
    rw [← e']; exact congrArg (· + _) (msum_congr fun a ha => by rw [(h a ha).2.1]))
  simp [ok]

/-- **Schnorr signatures in a group of prime order p**: with n slots and p ≤ 2^n the adversary forges with probability at least
1 − n/p, both if there is no seed and if the seed is public before the input. -/
theorem shown_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y : Type} [Mod (Arith.Zp p) Y] {g : Y} (hg : g ≠ 0)
    {m : Bool → In} {m' : In} (hm : m false ≠ m true) (hm' : ∀ b, m' ≠ m b) :
    let u := Arith.univ (Arith.Zp p)
    let S : Sigma _ _ Y In (Y × Y × In) _ := schnorr (unif u) u id g fun y r m => (y, r, m)
    let B := ros (Pt := Pt) S m m' (List.range n) (2 ^ ·) fun e a => (show Fin p from e).val.testBit a
    1 - n * (1 / (Arith.card (Arith.Zp p) : Nat)) ≤ Pre.preEuf S.shown S.vf u B ∧
    1 - n * (1 / (Arith.card (Arith.Zp p) : Nat)) ≤ Pre.preEuf S.seedFirst S.vf u fun y => ((B y).via (shifted S) ()).map Prod.fst := by
  intro u S B
  have hu : u ≠ [] := fun e => by have : (0 : Arith.Zp p) ∈ u := Arith.mem_univ _; rw [e] at this; cases this
  have he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m' := fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
  have a := shown_ros (Pt := Pt) S (κ := 1 / (Arith.card (Arith.Zp p) : Nat)) (fun c => le_of_eq'
    ((E_congr _ fun y => congrArg ind (decide_eq_decide.2 Iff.rfl)).trans (Comp.Mac.unif_point c))) (mass_unif hu) hu hu he hm hm'
    List.nodup_range (Con.binary_digits hn)
  rw [List.length_range] at a
  exact ⟨a, Rat.le_trans a (seed_first S (schnorr_fit (unif u) ⟨Arith.nodup_univ, Arith.mem_univ⟩ id hg he) _ _ _)⟩

end Frm.Sig
