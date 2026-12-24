import MoulinTables.Witness.Engine.Honest.MailBatch
import MoulinTables.Witness.Engine.Honest.Signs
import MoulinTables.Witness.Engine.Honest.Moved
import MoulinTables.Proof.Engine.Values
import MoulinTables.Proof.Engine.LawTouch

/-! # An honest run on the messages of the engine can sign -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (Meet resultOf hash_full)
open SeedEngine.Proof.Plain (wire_drawn wire_known wire_add wire_public)
open SeedEngine.Proof.Honest (Hits mean_meets)
open MoulinTables.Honest (only_bind only_map only_call only_forM only_pure)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key}

theorem point_alone {R : Type} [CommRing R] (π : Points p.Party R) (a : R) {g : Sets p.Party p.f → R} (z : ∀ U, U ≠ C' → g U = 0) (j) :
    π.at a (some j) g = π.fill a C'.1 (π.at a none g) 0 j := by
  simp only [Points.at, Points.point, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [sum_eq_single C' (fun U _ u => z U u) fun x => absurd (mem_univ _) x, sum_filter, sum_eq_single C' (fun U _ u => by simp [z U u]) fun x => absurd (mem_univ _) x]
  split_ifs with c
  · rw [π.phi_mem a c, mul_zero]
  · rfl
theorem fill_add {R : Type} [CommRing R] (π : Points p.Party R) (a : R) (B v y j) : π.fill a B v y j = π.fill a B v 0 j + π.fill a B 0 y j := by
  simp [Points.fill]
theorem map_fill' {ι R R' : Type} [CommRing R] [CommRing R'] {π : Points ι R} {π' : Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (y j) :
    φ (π.fill s B 0 y j) = π'.fill s' B 0 (fun l => φ (y l)) j := by
  subst hs
  have inv (a b : R) (u : IsUnit (a - b)) : φ (Ring.inverse (a - b)) = Ring.inverse (φ a - φ b) := by
    obtain ⟨u, e⟩ := u
    rw [← map_sub, ← e, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm
  simp only [Points.fill, Points.phi, zero_mul, zero_add, map_mul, map_sum, map_prod, map_sub, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [inv _ _ (by simpa using (z l).neg)]
  exact congrArg _ <| congrArg _ (prod_congr rfl fun u hu => by rw [inv _ _ (π.apart _ _ (ne_of_mem_erase hu).symm)])

/-- The true points after the batch differ from those with zeros at `C⁺` only as `Moved` allows, if `e_u` is zero. -/
theorem moved (ok : F.Ok) {υ d hid rid} {a : F.Index} (ha : a.val = 0) (hr : F.name rid a = 0) (sl : F.kitSlot 0 = default) {s : F.Home}
    (m : Mailed (truePlan X write lead back key υ d) key hid rid a s)
    (eu : ∀ c, Over.shown ((hid.mix (table F C' υ)).src rid) key.2 (.cover a c) = 0) :
    let q := truePlan X write lead back key υ d; let h := q.hand ((hid.mix q.known).src rid)
    ∃ named Y, ∀ j ∈ p.preparers, Moved C'.1 Y j (s.mine j) (learn (keyMine F C' key j) rid (resultOf q.prog rid h (q.prog.run h (fun _ => ()) named q.prog.depth) d j)) := by
  intro q h
  obtain ⟨salt, e₀, out, -, -, ⟨-, -, g', y, sh, ou⟩, mine, v, rfl, ex⟩ := m
  refine ⟨q.prog.inView e₀, { mask := y .wide (a, none), bit := fun b j => F.embE (y .bit (a, b) j) }, fun j hj => ?_⟩
  set e := q.prog.run h (fun _ => ()) (q.prog.inView e₀) q.prog.depth with he
  have o₁ := Option.some.inj (ou j ⟨hj, notMem_empty _⟩)
  have fair : Fair key.2 h := fun _ => rfl
  have zero (U) (u : U ≠ C') : h.t U = withRounds (fun _ => (default, 0)) (υ v.rid) U := if_neg u
  let o := order (F := F) fun _ => d
  let res := resultOf q.prog v.rid h e d j
  have val (k w) : ((out j).held k w).bind (·.value) = (res.held k w).bind (·.value) := by
    rw [o₁]; simp only [res, resultOf]; cases q.prog.out k w <;> rfl
  have gen (k w) : (((out j).held k w).map (·.point)).getD 0 = ((res.held k w).map (·.point)).getD 0 +
      ((q.prog.out k w).map fun u => (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 0 (y k w) j).getD 0 := by
    rw [o₁]; simp only [res, resultOf]
    cases z : q.prog.out k w with
    | none => simp
    | some u =>
      have := (Proof.fills _ _ (F.kind k).pts _ ((F.kind k).isSlot u.wire.slot) C'.1 _ (y k w)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh k w u z) j trivial
      exact this.trans (fill_add ..)
  let h' := ((q.live salt j v).world (hid.mix q.known)).toHand
  let e' := q.prog.replies v.seen
  have same (k w) (H : ∀ u, q.prog.out k w = some u → q.prog.wire u.wire (some j) h' e' =
      (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 (q.prog.wire u.wire none h e) 0 j) :
      (((out j).held k w).map (·.point)).getD 0 = ((res.held k w).map (·.point)).getD 0 := by
    rw [ex j]; simp only [res, resultOf, Live.result]
    cases z : q.prog.out k w with
    | none => erw [z]; rfl
    | some u => erw [z]; exact H u z
  have dr {k : Sort' p} (s) (f : F.Sources → (F.kind k).V) (z : ∀ r, (F.kind k).up (f { (default : F.Sources) with round := r }) = 0) (e₁ e₂) :
      q.prog.wire (draw s k f) (some j) h' e₁ = (F.kind k).pts.fill ((F.kind k).slot s) C'.1 (q.prog.wire (draw s k f) none h e₂) 0 j := by
    erw [wire_drawn, wire_drawn]; exact point_alone _ _ (fun U u => by rw [show h'.t U = h.t U from rfl, zero U u]; exact z _) j
  have ow {k : Sort' p} (s l) (f : F.Sources → (F.kind k).V) (z : ∀ r, (F.kind k).up (f { (default : F.Sources) with round := r }) = 0) :
      q.prog.wire (owned s k l f) (some j) h' e' = (F.kind k).pts.fill ((F.kind k).slot s) C'.1 (q.prog.wire (owned s k l f) none h e) 0 j := by
    erw [wire_known, wire_known]
    exact point_alone _ _ (fun U u => by
      unfold without; split_ifs
      exacts [rfl, by beta_reduce; rw [show h'.t U = h.t U from rfl, zero U u]; exact z _]) j
  have first {b : F.Index} (hb : b.val < 1) : b = a := Fin.ext (by omega)
  have un {k w u} (hu : q.prog.out k w = some u) : o.out (C := ∅) (C' := C') k w = some u := hu
  have pz (w) := same .zero w fun u hu => by
    obtain ⟨b, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact dr (k := .zero) default (·.μ b i) (fun _ => rfl) e' e
  have pl (t w) := same (.lane t) w fun u hu => by
    obtain ⟨b, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact dr (k := .lane t) default (·.μ b i) (fun _ => rfl) e' e
  have pk (w) := same .key w fun u hu => by
    obtain ⟨b, l, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact ow (k := .key) _ l (·.seed b l i) fun _ => rfl
  have pg (w) := same .guard w fun u hu => by
    obtain ⟨b, l, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu <;> cases hu
    exacts [dr (k := .guard) default (·.guard b l i) (fun _ => rfl) e' e, ow (k := .guard) default l (·.guard b l i) fun _ => rfl]
  have pt (w) := same .toss w fun u hu => by
    obtain ⟨b, x⟩ := w; replace hu := un hu; simp only [Order.out] at hu; split_ifs at hu
    obtain rfl := Option.some.inj hu
    rcases x with x | ⟨l, ⟨_ | _ | _ | i, hi⟩⟩
    exacts [dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, ow (k := .toss) default l (·.toss b _) fun _ => rfl,
      dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, by omega]
  have ps (b c) := same .wide (b, some c) fun u hu => by
    replace hu := un hu; rw [Order.out] at hu; split_ifs at hu with hb; cases hu
    obtain rfl := first hb
    have has : o.Has (Spot.cover (F := F) b c).item := hb
    have z : e (.cover b c) = 0 := (Worth.shown_run ok (fun _ => fair) has trivial (le_max_left ..)).trans (eu c)
    have role : q.prog.role (.cover b c) = .opened _ (coverForm b c) .covered := if_pos has
    have z' : e' (.cover b c) = 0 := by
      have := congrFun (congrArg (·.shown) ((ex j).symm.trans o₁)) (.cover b c)
      simp only [Live.result, Program.showing, Program.pub] at this
      erw [role] at this
      exact this.trans z
    have u0 : (F.kind .wide).up ((up 0 : ℕ) : Fp) = 0 := by rw [show up 0 = 0 by decide +kernel, Nat.cast_zero]; exact map_zero F.R.up
    have sp (o h₁) (e₁ : (F.setting ∅ C').Replies) (z : e₁ (Spot.cover b c) = 0) : q.prog.wire ((draw default .wide fun t => (up (t.r b c) : Fp)).add
        (MoulinCores.Run.const default _ fun e => (up (e (.cover b c)) : Fp))) o h₁ e₁ = q.prog.wire (draw default .wide fun t => (up (t.r b c) : Fp)) o h₁ e₁ :=
      by
      refine (wire_add q.prog o h₁ e₁ ?_).trans ?_
      · rfl
      · rw [MoulinCores.Run.Wired.wire_const q.prog, z]; exact (congrArg _ u0).trans (add_zero _)
    dsimp only
    rw [sp _ _ _ z, sp _ _ _ z']
    exact dr (k := .wide) default (fun t => (up (t.r b c) : Fp)) (fun _ => u0) e' e
  have ex0 : ∃ b, (0 : Name) = F.name v.rid b := ⟨a, hr.symm⟩
  have ch : ex0.choose = a := Fin.ext ((Nat.eq_zero_of_add_eq_zero_left ex0.choose_spec.symm).trans ha.symm)
  have off {n : Name} (ne : n ≠ 0) (x : ∃ b, n = F.name v.rid b) : ¬ x.choose.val < 1 := fun c => ne (x.choose_spec.trans (first c ▸ hr))
  rw [mine j hj, Moved]
  simp only [learn, val, pz, pl, pk, pg, pt, ps]
  congr 1
  · funext n
    by_cases z : n = 0
    · subst z; rw [update_self, dif_pos ex0, dif_pos ex0, ch, gen, show q.prog.out .wide (a, none) = _ from if_pos (show a.val < 1 by omega)]; rfl
    · rw [update_of_ne z]
      split_ifs with x
      · rw [gen, show q.prog.out .wide (x.choose, none) = none from if_neg (off z x)]; exact add_zero _
      · rfl
  · funext n b
    by_cases z : n = 0
    · subst z
      rw [update_self, dif_pos ex0, dif_pos ex0, ch, gen, show q.prog.out .bit (a, b) = _ from if_pos (show a.val < 1 by omega), map_add]
      exact congrArg _ (map_fill' F.embE F.pointsE.1 (F.isSlotE _) ((F.pointsE.2 _).trans (congrArg _ (ha ▸ sl))) ..)
    · rw [update_of_ne z]
      split_ifs with x
      · beta_reduce; rw [gen, show q.prog.out .bit (x.choose, b) = none from if_neg (off z x)]; exact congrArg _ (add_zero _)
      · rfl

/-- The moves of a batch read no oracle of `Wire/Game`. -/
def Early {Z : Type} : Bytes ⊕ F.Turn ∅ C' Z → Prop | .inr (.key ..) | .inr (.fix _) | .inr (.draw _) | .inr (.start ..) | .inr (.collect ..) | .inr (.engine _) => True | _ => False
theorem early_mail (d) : Only Early (prepareMail X write lead back d) := by
  have fold {α : Type} {f : α → p.Party → F.MailPlayer ∅ C' α} (h : ∀ a j, Only Early (f a j)) (l : List p.Party) (a) : Only Early (l.foldlM f a) := by
    induction l generalizing a with
    | nil => trivial
    | cons j l ih => rw [List.foldlM_cons]; exact only_bind (h ..) ih
  have via {α : Type} (m : Prog (F.setting ∅ C').Call (Call.Ans _) α) : Only Early (m.via toMail) := by
    induction m with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask z k ih => exact only_bind (by cases z <;> first | trivial | exact only_call trivial) ih
  have one (x) (h : Early (F := F) (C' := C') (.inr x)) : Only Early (mail (.inr x)) := only_call h
  exact only_bind (one _ trivial) fun _ => only_bind (one _ trivial) fun _ => only_bind (fold (fun _ j => only_map _ (one (.draw j) trivial)) ..) fun _ =>
    only_bind (fold (fun _ j => only_map _ (one (.start j _) trivial)) ..) fun _ => only_bind (via _) fun _ =>
      only_bind (only_forM (fun j => only_bind (one (.collect j 1) trivial) fun _ => only_pure _) _) fun _ => only_pure _
theorem early_free {N H g g' υ hash} {α : Type} {m : F.MailPlayer ∅ C' α} (h : Only Early m) {s r}
    (hr : r ∈ (lawWith (onMail X N H g key υ hash) m s).support) : r ∈ (lawWith (onMail X N H g' key υ hash) m s).support := by
  have all {ι : Type} (g : (z : Wire.Table F.R) → z.Val) (f : ι → Prog (F.setting ∅ C').Call (Call.Ans _) Unit) (l : List ι) : plainOn H g (l.forM fun i => port (f i)) = l.forM f := by
    induction l with
    | nil => rfl
    | cons i l ih => erw [plain_bind, plain_port]; exact congrArg _ (funext fun _ => ih)
  have one (x) (hx : Early x) (s) : onMail X N H g key υ hash x s = onMail X N H g' key υ hash x s := by
    obtain ⟨s, u⟩ := s
    rcases x with _ | x
    · exact hx.elim
    rw [onMail, onMail, step_turn, step_turn]
    congr 2
    cases x <;> first | exact hx.elim | skip
    all_goals simp only [turn]
    case key => split_ifs <;> first | rfl | simp only [plain_bind, all]; rfl
    case collect j n => cases s.runs j n <;> first | rfl | simp only [Option.elim_some, plain_map, plain_port]
    case engine => simp only [plain_map, plain_port]
    all_goals split_ifs <;> first | rfl | simp only [plain_map, plain_port]
  induction m generalizing s with
  | ret a => exact hr
  | draw l k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b (h b hb) hr⟩
  | ask x k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, one x h.1 s ▸ hb, ih _ (h.2 _) hr⟩
theorem real_of_fixed {G : Setting} [G.Chosen] {X : G.Profile} {hash hid u} {A : Prog G.Call (Call.Ans _) Prop}
    (h : (True, u) ∈ (lawWith (fun z u => fixed hash (engine X z u)) A (Real.first hid)).support) : 0 < (real X).Pr A := by
  have two : (True, u) ∈ (lazy (Setting.Hash.law _) (A.serve (engine X) (Real.first hid)) fun _ => none).support := by
    refine MoulinCores.Witness.lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [MoulinCores.Wire.Witness.Run.fixed_serve]
    exact h
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨x, hx, e⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨(Real.first hid, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨hid, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨x, hx, congrArg Prod.fst e⟩⟩

theorem signsOnEngine (hv : Verdict) (hk : KnownErrors) (hs : Shifts) : SignsOnEngine := by
  intro p F C' X k N r ε S d msg write lead back J big most s₁ s₂ hS cS hN rk hr hT lay rd bk
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  have hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) := MoulinTables.Witness.answer_admitted.2
  have fit := fit_sampleInBall _ hc
  obtain ⟨g, wide⟩ := Wire.Witness.wide_met (C := ∅) J.rings (empty_subset _) C'.2
  have hn := MoulinTables.Honest.nonce_reaches key 0 0 ({} : Vault p)
  obtain ⟨eo, κ, hw, pass⟩ := MoulinTables.Honest.kit_reaches hv hk J.profile key fit (hs _ _ h1 h2 ht fit) (MoulinTables.Honest.calm key 0) rfl rfl 0 0
    ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ True
  obtain ⟨e, he, σ, eσ, val, sg⟩ := closes_at J.profile J.rings C'.2 J.frame.panels hS cS hN rk hr hT h1 h2 hc wide
    ⟨update ({} : Vault p).nonces 0 (MoulinTables.Honest.calm key 0), update ({} : Vault p).kits 0 κ, ({} : Vault p).coins, ({} : Vault p).shifts⟩
    (fun a => by dsimp only; rw [update_apply]; split_ifs <;> rfl) rfl fun w => by
      replace pass := pass.2 trivial
      unfold Vault.Passes
      dsimp only
      rwa [update_self, update_self]
  let a : F.Index := ⟨0, most⟩
  obtain ⟨t, υ, vn, vk, vc, keys, sh⟩ := exists_streams (C' := C') lawTouch J.frame key a (g (.coinKeys 0)) (g (.kitKeys 0)) hn hw
  let rid : F.Dg := (Fintype.equivFin F.Dg).symm ⟨0, Fintype.card_pos⟩
  have nm : F.name rid a = 0 := by simp [Frame.name, rid, a]
  have fair : ((order fun _ => d).program (X.layout (order fun _ => d))).Fair :=
    (J.rules _ (by simp only [Order.Fits, order]; omega)).2.2.2.2.2.2.2.2.1
  have off (c : (F.setting ∅ C').Rg) : ∃ x : ((F.setting ∅ C').ring c).Λ, ¬ Meets ((F.setting ∅ C').ring c).node x := by
    by_contra! all
    have := mean_meets (P := (order fun _ => d).program (X.layout (order fun _ => d))) fair 0 c
    rw [mean_congr _ fun x _ => ind_pos (all _), mean_const] at this
    have le : 16 ≤ residues ((F.setting ∅ C').ring c).Λ := by
      rcases c with _ | c | _ | _
      exacts [big.trans (J.fields.2.1.trans_eq (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr
        (Equiv.ofBijective _ ⟨(IsLocalRing.residue F.R.K).injective, IsLocalRing.residue_surjective⟩)))), c.elim, big.trans J.fields.2.2.1, big.trans J.fields.2.2.2]
    have k : (16 : ENNReal) ≤ residues ((F.setting ∅ C').ring c).Λ := by exact_mod_cast le
    exact absurd (this.trans (ENNReal.div_le_div_left k _)) (not_le.2 (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num))
  choose x hx using off
  have onto (r : ℕ) : ∃ y, ((order fun _ => d).program (X.layout (order fun _ => d))).coins r y = fun c => (0, x c) := by
    exact ((PMF.mem_support_map_iff ..).1 ((congrArg PMF.support (fair.1 r)).ge (PMF.mem_support_uniformOfFintype _))).imp fun _ h => h.2
  choose y hy using onto
  let hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z := fun
    | .name _ => rid | .chain r d _ => (d, y r) | z => (Setting.Hash.law _ z).support_nonempty.some
  let hid : (F.setting ∅ C').Table := { zero F C' with src := fun _ _ => t }
  obtain ⟨⟨k', s, u⟩, hx', ek, m⟩ := meet_mail (N := N) (H := H) (g := g) (υ := fun _ => υ) (hash := hash) (lead := lead) (a := a) J ht hid rfl lay rd bk
    (fun _ => rfl) fun r _ _ ⟨c, _, _, _, z⟩ => hx c (by change Meets _ (Program.coins _ r (y r) c).2 at z; rwa [hy] at z)
  dsimp only at ek m
  replace ek := ek.trans (congrArg (fun n => some (key.pub, n)) nm)
  subst ek
  obtain ⟨named, Y, mv⟩ := moved J.frame rfl nm s₂ m fun c => by
    simp only [update_self] at vn
    have := congrFun (congrArg (fun n : Nonce p.seeds => n.reply) vn) c
    refine this.symm.trans ?_
    have z {m : ℕ} (l : Fin m) (b) : Negacyclic.mul (Negacyclic.elt (0 : Vec m ℤ) l) b = 0 := funext fun i => by simp [Negacyclic.mul, Negacyclic.elt]
    simp [MoulinTables.Honest.calm, product, cross, z]
  obtain ⟨-, -, -, sf, desk, -⟩ := m
  have desk' : s.desk = { book := filled 0 p key.pub } := desk.trans (by erw [nm]; rfl)
  obtain ⟨g', mir⟩ := mirrorsMoved p F C' N ε H g _ _ _ _ _ _ _ (F.mailPorts ∅ C') (parties X hash) key (fun _ => υ) s u _ _ Y J.profile J.rings desk'
    (sf.trans sh.symm) (fun j hj => ⟨_, holds valuesOut J.frame (fun _ => rfl) rfl nm ⟨s₁, s₂⟩ (fun U z => by
      have : Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ) U = _ := if_neg z
      exact ⟨congrArg (·.1.seed) this, congrArg (·.1.guard) this, congrArg (·.1.toss) this⟩) vn vk vc keys, mv j hj⟩) (closing_after ..)
  obtain ⟨e', he', a₁, a₂⟩ := mir e (desk' ▸ he)
  exact real_of_fixed (mem_signingOn (g := g') (υ := fun _ => υ) hkey (mem_lawWith_seq.2 ⟨_, early_free (early_mail d) hx', he'⟩) (a₁.trans eσ) val (a₂ ▸ sg))

end MoulinTables.Run.Honest
