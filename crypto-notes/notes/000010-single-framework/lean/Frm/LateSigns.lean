import Frm.LateSumTop
import Frm.LateForge
import Frm.AdWFairTop
namespace Frm.Late
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Arr (Rule sessions scriptThen prepare prepared)
open Frm.Mac.Vs (capBox ordinaryVs simVs)
variable {Pt F X Y In HX HY : Type} [Field F] [Mod F X] [Mod F Y] (G : Sigma F X Y In HX HY) {m g : Nat} {uY : List HY}

/-- Deal the key and nonce g to the honest members of V among the holders H, let them approve a, run two steps on the set W with the
quorum V, and verify (R, z) under the public key. -/
noncomputable def signLate (cor : Pt → Bool) (g : Nat) (H W V : List Pt) (a : In) :
    Prog (Arr.AQ Pt (Pub Pt Y) In Nat (Y × X) HX (Std.SA Pt)) (Arr.AB (Pub Pt Y) (Y × X) HY (Pub Pt Y ⊕ Bool)) Bool :=
  scriptThen (prepare mkSlot g H (honest cor V)) ((honest cor V).map (·, a, none)) (fun p => ⟨g, p, a, W, V, 2, fun _ => (0, 0)⟩)
    fun p vs => G.vf (p.headD (mkSlot H)) a (Key.sigOf (K := F) vs)
theorem sessions_sign {cor : Pt → Bool} {may cap} {H W V : List Pt} {a : In} (hY : uY ≠ []) (hg : G.gen.mass = 1) (hX : G.uX ≠ [])
    (lt : g < m) (hH : V ⊆ H) (h0 : honest cor V ≠ []) (hn : Arr.Within cap ((honest cor V).length * 3))
    (hρ : ∀ y, may ⟨g, [.key y, mkSlot H], a, W, V, 2, fun _ => (0, 0)⟩ ((honest cor V).map (·, a, none)).reverse)
    {A' C'} {R : Res _ _ A' C'} {net} (h : Realizes 0 (sessions (late G) cor ⟨may, fun _ _ => True, cap⟩ 0 uY (Forge.src G m)) net R) :
    ((net.absorb (signLate G cor g H W V a)).out R.sys).E ind = 1 := by
  let S := Forge.src (Pt := Pt) G m
  let rc : Std.SSt Pt X → Nat → Pub Pt Y × X := fun s j => match j with
    | 0 => (.key (G.φ s.k), s.k)
    | _ + 1 => (mkSlot H, ((s.slot g).map (·.2)).getD 0)
  have tw : ∀ k x, (fun j => (rc (prepared g H (honest cor V) k x) j).2) = Std.two k x := fun k x => funext fun j => by
    cases j <;> simp only [rc, prepared, Std.two, put_self, Option.map_some, Option.getD_some]
  have e := Arr.run_prepare (gen := G.gen) (pub := (G.alg (Pt := Pt)).pub) (D := fun _ => unif G.uX) (mk := mkSlot) (H := H) lt
    fun _ x => hH (mem_honest.1 x : _ ∧ cor _ = false).1
  have k : ((signLate G cor g H W V a).out (sessions (late G) cor ⟨may, fun _ _ => True, cap⟩ 0 uY S).sys).E ind = G.gen.E fun x =>
      (unif G.uX).E fun y => (((Std.trace (late G) g [.key (G.φ x), mkSlot H] a (Std.two x y) 2 []).prog.bind fun vs =>
        G.vf (Pt := Pt) (.key (G.φ x)) a (Key.sigOf (K := F) vs)).run (lazy uY) []).E fun r => ind r.1 := by
    refine (Arr.sessions_then (fun s p m vs => Arr.all_std (Std.all_imp (fun o h φ e => (h φ e).reads)
      (Arr.std_all (Key.late_maps G s p m vs)))) _ _ _ _ rc (fun z hz => ?_) ind).trans ((e _).trans ?_)
    · obtain ⟨x, -, hz⟩ := supp_bind (Comp.supp_eqv e hz)
      obtain ⟨y, -, rfl⟩ := supp_map hz
      refine ⟨fun i hi j hj => ?_, rfl, h0, hρ _, hn, Arr.all_of (fun _ => trivial) _⟩
      simp only [late, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [S, Forge.src, Std.stdSrc, prepared, rc, put_self, hi, Sigma.alg]
    · simp only [E_bind, E_map, tw]; rfl
  have one := k.trans ((E_congr _ fun x => (E_congr _ fun y => Key.late_valid G hY g H a x y).trans (mass_unif hX)).trans hg)
  refine (Arr.obtains h (Rat.le_antisymm (mass_le_one _) ?_) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩).trans one
  exact one ▸ E_mono _ ind_le_one

/-- Five parties, of which party 0 is corrupt, and allowed sets of three or more. -/
def five : Pol (Fin 5) := ⟨fun j => decide (j = 0), Dl.Big 3⟩
/-- No resets, and the test use on holders and set. -/
def under (use quo : List (Fin 5) → List (Fin 5) → Prop) (named : Bool) : Par (Fin 5) := ⟨use, quo, fun _ => false, named⟩
theorem five_meets {Pb Sl O : Type} (Γ : Prg (Fin 5) Pb In Sl X O HX HY) {quo named}
    (h : ∀ W V, Dl.Big 3 W → quo W V → Dl.Big 3 V) : Meets Γ five (under (Among 4) quo named) :=
  meets_tested Γ _ _ (bad := [0]) (res := []) (fun _ x => List.mem_singleton.2 (of_decide_eq_true x)) nofun (fun _ _ x => x) h (by decide)
theorem five_honest {W : List (Fin 5)} (h : Dl.Big 3 W) : 2 ≤ (honest five.cor W).length := by
  have := Comp.Late.len_split W five.cor
  have := Comp.Late.len_le (m := [0]) (h.1.filter five.cor) fun j x => List.mem_singleton.2 (of_decide_eq_true (List.mem_filter.1 x).2)
  have := h.2; simp only [List.length_singleton] at *; unfold honest; omega
theorem approves {cor : Pt → Bool} {V : List Pt} {a : In} {i} (x : i ∈ honest cor V) :
    (i, a, (none : Option (List Pt))) ∈ ((honest cor V).map (·, a, none)).reverse := List.mem_reverse.2 (List.mem_map_of_mem x)

/-- **The number of holders has to be tested.** Schnorr among five parties, sets of three or more, one corrupt party. If parties begin only on
slots with at most four holders, each forgery is an EUF-CMA forgery. If they test only that the set lies among the holders, the
adversary names all five as holders and forges. -/
theorem size_needed {m₀ m₁ m₂ : In} {pr : Rat} (lt : g < m) (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (hY : uY ≠ [])
    (hp : ∀ c, (unif uY).Pr (fun h => decide (G.chal h = c)) ≤ pr) (he : ∀ y r, G.enc y r m₀ ≠ G.enc y r m₁) (n0 : m₂ ≠ m₀) (n1 : m₂ ≠ m₁) :
    let Z := under (Among 4) whole true; let Z' := under (fun H W => W ⊆ H) whole true
    (∀ T, forge five true G.vf (Forge.real G five Z m uY) T ≤ cma G.alg G.vf uY (Ev.toCma (((sim (late G) five Z (Forge.lin F five) _ _).comp
      (Std.simStd (late G) five mkSlot some m (simLate (K := F)))).absorb T))) ∧
    1 - pr ≤ forge five true G.vf (Forge.real G five Z' m uY)
      (Forge.forger G five Z' g [0, 1, 2, 3, 4] [0, 1, 2] [0, 1, 2] [0, 3, 4] [0, 3, 4] 1 3 m₀ m₁ m₂) :=
  ⟨Forge.bounded _ (five_meets _ fun _ _ o (q : _ = _) => q ▸ o) (counts_whole _ _ _ rfl) hY,
    Forge.forges lt hg hX hY hp he n0 n1
      (fun U o => let ⟨j, x⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le Nat.two_pos (five_honest o)); ⟨j, mem_honest.1 x⟩)
      (show _ ⊆ _ by decide) ⟨by decide, by decide⟩ rfl (fun _ x => x) (by decide) (by decide) (by decide) rfl
      (show _ ⊆ _ by decide) ⟨by decide, by decide⟩ rfl (fun _ x => x) (by decide) (by decide) (by decide) rfl (by decide)⟩

variable {pt inv : Fin 5 → F} (h : Dl.Few 1 pt inv [0] five.cor) (hY : uY ≠ []) (hg : G.gen.mass = 1) (hX : G.uX ≠ []) (lt : g < m)
  {H W : List (Fin 5)} (use : Among 4 H W) (a : In)
include h hY hg hX lt use
/-- **One system with quorums is secure and signs.** Schnorr on Shamir shares of degree 1 among five parties, four holders for each
nonce and quorums of three: the system realizes the ideal execution, and the honest members of a set of four sign alone. -/
theorem schnorr_quorum (ok : Dl.Big 4 W) :
    let B := Forge.lin (X := X) (Y := Y) F five; let Sh := Dl.sham 1 pt inv [0]; let Z := under (Among 4) (Quo.atLeast 3) false
    let R := scheme (late G) five Z uY (Quo.engine Sh B (Quo.atLeast 3) ((Lss.deal Sh B.cor 0).on (Forge.src G m)))
    Realizes 0 R (simOn (late G) five Z B (Quo.sim Sh B.cor (Quo.atLeast 3) _ _)) (ideal (late G) (quorumPol five Z) 0 uY (Forge.src G m)) ∧
    (((netOn (late G) five ((Lss.relay Sh B.cor (fun i r V e => (i, r, V, e)) _ _).comp
      (((Lss.reading _ _ X _ _).left _ _).right _ _))).absorb (signLate G five.cor g H W (honest five.cor W) a)).out R.sys).E ind = 1 := by
  intro B Sh Z R
  let D := Dl.stdBorn G.gen (G.alg (Pt := Fin 5)).pub (fun _ => unif G.uX) mkSlot m
  have o : Dl.Big 3 W := ⟨ok.1, Nat.le_of_succ_le ok.2⟩
  have hh : honest five.cor (honest five.cor W) = honest five.cor W := by simp [honest]
  refine ⟨quorum_engine _ _ _ Z B rfl (fun _ _ x => x.reads) (five_meets _ fun _ _ _ q => ⟨q.1, q.2.2⟩) (counts_quorum _ Z _ rfl) uY _
    (Quo.quorum_lss Sh B _ h.hides (h.quorum fun _ ⟨_, _, q⟩ => ⟨q.1, q.2.2⟩) (fun _ _ x => x) _), ?_⟩
  refine sessions_sign G (cap := none) hY hg hX lt (fun _ x => use.1 (mem_honest.1 x).1) ?_ (fun _ => nofun) ?_
    (shamir_complete (late G) five B (Among 4) (fun _ => false) (T := 3) (d := 1) (f := 1) rfl (fun _ _ x => x)
      ⟨fun _ => Lss.lin_echo, fun s p m vs => Arr.std_all (Key.late_maps G s p m vs)⟩ h.dif h.mem h.len (Nat.le_refl _) uY _
      ⟨D.Ok, D.ok0, fun s x r i k => D.okS s x r k i, fun s q i => let ⟨o, e, _⟩ := D.read s q.1 q.2 i; ⟨o, e⟩⟩)
  · rw [hh]; exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.two_pos (five_honest o))
  · exact fun y => ⟨⟨H, rfl, use⟩, o, ok.1, o, ok.2, rfl, fun i x => approves (hh.symm ▸ x), Nat.two_pos⟩
/-- **One system with a sum first is secure and signs.** Schnorr on verified sums from the ordinary dealer, with m nonces, among five
parties with four holders for each nonce: the system realizes the ideal execution with error n |F|^(-lam), and each set of three
or more holders signs if the cap n allows three deliveries to each honest member. -/
theorem Sum.schnorr_sum {lam n : Nat} (U : Mac.Vs.Lists (Fin 5) F X (Y × X) lam (m + 1)) (ok : Dl.Big 3 W)
    (hn : (honest five.cor W).length * 3 ≤ n) :
    let B : BoxPar (Fin 5) X (Y × X) := capBox F five.cor five.ok (m + 1); let Z := under (Among 4) whole true
    let D := Dl.stdBorn G.gen (G.alg (Pt := Fin 5)).pub (fun _ => unif G.uX) mkSlot m
    let R := Sum.scheme (late G) five Z uY (ordinaryVs 1 pt inv B n U D)
    Realizes (n * ((U.fld.length : Rat)⁻¹) ^ lam) R
      (((((simVs _ 1 pt inv [0] B.cor n U D.born).right _ Unit).left HX HY).right _ Unit).comp
        (Sum.sim (fun _ => true) (late G) five Z B _ _)) (ideal (late G) five 0 uY (Forge.src G m)) ∧
    (((Sum.netOn (late G) five.cor ((Mac.Vs.relay B.cor).comp (((Mac.Vs.auAdder _ (Y × X) lam (Dl.sham 1 pt inv [])
      (Frm.Sum.coOf (Dl.sham 1 pt inv [])) B.cor _ _).left _ _).right _ _))).absorb (signLate G five.cor g H W W a)).out R.sys).E ind = 1 := by
  intro B Z D R
  have hQ : ∀ W, B.Q W → Dl.Big (1 + 1) W := fun _ o => ⟨o.1, Nat.le_of_succ_le o.2⟩
  refine ⟨Sum.ordinary_realizes _ five Z B rfl rfl h hQ (fun _ _ x => x.1) n U uY D (five_meets _ fun _ _ o (q : _ = _) => q ▸ o)
    fun _ _ x => x.2, ?_⟩
  refine sessions_sign G hY hg hX lt use.1 (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.two_pos (five_honest ok)))
    (fun _ z => Option.some.inj z ▸ hn) (fun y => ?_)
    (Sum.ordinary_complete (late G) five Z B rfl rfl h hQ (fun _ _ x => x.1) n U uY D
      ⟨fun q l => Fits (late G) q five Z B l ∧ Sum.Opens (late G) B q, fun _ _ => True, some n⟩ rfl fun _ _ x => x)
  refine ⟨⟨⟨H, rfl, use⟩, ok, ok, fun _ x => x, rfl, ok.1, fun i x c => .inl (approves (mem_honest.2 ⟨x, c⟩)), Nat.two_pos⟩,
    fun vs => Std.all_imp (fun o k φ e => ⟨k φ e, ?_⟩) (Arr.std_all (Key.late_maps G _ _ _ vs))⟩
  simp only [late, List.mem_cons, List.not_mem_nil, or_false]; omega

end Frm.Late
