import Frm.LssMutBase
import Frm.LssInst
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The parties of the MPC layer on tags that are valid for each sender in tc and for what an honest sender has sent. -/
noncomputable def engineT (S : Par Pt R K) (B : BoxPar Pt X O) (tc : Pt → Bool) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) := (parties S B).on (Y.par (tags tc (Msg Pt R L X O)))
/-- **The MPC layer without tags**: each tag is valid. -/
noncomputable def untagged (S : Par Pt R K) (B : BoxPar Pt X O) (Y : Src Pt Pb (R → X) A C) := engineT (L := L) S B (fun _ => true) Y
/-- The parties in H request r, and then the adversary makes the deliveries l. -/
def askThen {N D : Type} (H : List Pt) (r : Req Pt L X O) (l : List N) : Prog (BH Pt L X O ⊕ (N ⊕ A)) (BB Pb O ⊕ D) Unit :=
  (calls (H.map fun j => .inl (.opn j r))).bind fun _ => calls (l.map fun q => .inr (.inl q))
omit [CommRing K] [Mod K X] [Mod K O] in
theorem Only.bind {Q Z α β : Type} {ok : Q → Prop} {P : Prog Q Z α} (h : Only ok P) {f : α → Prog Q Z β} (hf : ∀ x, Only ok (f x)) :
    Only ok (P.bind f) := by
  induction P with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
omit [CommRing K] [Mod K X] [Mod K O] in
theorem only_askThen {N D : Type} {H : List Pt} {j : Pt} (hj : j ∉ H) (r : Req Pt L X O) (l : List N) :
    Only (Sum.elim (· ≠ .opn j r) fun _ => True) (askThen (A := A) (Pb := Pb) (D := D) H r l) :=
  (only_calls fun q m => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; intro e; cases e; exact hj hi).bind fun _ =>
    only_calls fun q m => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 m; trivial

variable {S : Par Pt R K} {B : BoxPar Pt X O}
theorem row_zero (c : Nat) (k : R) : S.row c (0 : X) (fun _ => 0) k = 0 := by
  simp only [Par.row, smul_zero, msum_zero, madd_zero (K := K)]
theorem share_zero (i : Pt) : S.share (fun _ => 0) (0 : X) i = fun _ => 0 := funext fun k => by
  simp only [Par.share, row_zero, smul_zero, madd_zero (K := K), ite_self]
def Blank (K : Type) [CommRing K] [Mod K X] (s : (Cache Unit X × Vis X) × Unit) : Prop :=
  Good (fun _ => 0) s.1.1 ∧ ∀ k, s.1.2.at K k = fun _ => 0
theorem deal_gives (cor : Pt → Bool) (i : Pt) : Gives (wrap (dlH S cor 0) (cH Pt 0)) (Blank K) i fun _ _ => (0 : X) :=
  fun ⟨⟨c, v⟩, u⟩ g j => by
    obtain ⟨p, p', s', -, e⟩ := (cH_gives (0 : X) i).read1 (c := c) (s := u) trivial g
    refine ⟨p', ((c.keep g (p, 0), v.fix K (g, S.com i)), s'), ⟨j.1.keep g p, fun k => (Vis.fix_at v _ k).trans (j.2 k)⟩, fun G => ?_⟩
    have a := (j.1.keep g p).all
    have b := j.2 (g, S.com i)
    dsimp only at a b
    simp only [wrap, dlH_eq, E_map, E_run_map, e, a, b, share_zero]
theorem ent_zero {r : Req Pt L X O} (hr : Lin K r.G r.fn) (i : Pt) {c : Cache Unit (R → X)} (h : Good (fun _ _ => 0) c) :
    S.ent i r (c.val fun _ => 0) = fun _ => 0 := funext fun k => by simp only [Par.ent, h.all, hr.zero, ite_self]

noncomputable def sysT (S : Par Pt R K) (B : BoxPar Pt X O) (tc : Pt → Bool) : Step (RS Pt R Unit L X O Unit)
    (BH Pt L X O ⊕ EA Pt R L X O (DN Pt X ⊕ Empty)) (BB Unit O ⊕ EC Pt R L X O (Option (R → X) ⊕ Empty)) :=
  two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH tc)))
    (onAdv (paN S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH tc))
      (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA))
theorem sysT_eq (tc : Pt → Bool) : (engineT (L := L) S B tc ((deal S B.cor 0).on (const Pt 0))).sys.step = sysT S B tc := by
  funext s q
  rcases q with q | (q | ((q | q) | q)) <;> rfl
def May (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (r : Req Pt L X O) (H : List Pt) : Prop :=
  (∀ j ∈ H, B.cor j = false ∧ j ∈ r.W) ∧ B.Q r.W ∧ B.adm r.G r.fn ∧ Lin K r.G r.fn
theorem all_ask (tc : Pt → Bool) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) (ad : Step (RS Pt R Unit L X O Unit) A C) :
    ∃ s : RS Pt R Unit L X O Unit, (∀ j ∈ H, (j, r, fun _ => 0) ∈ s.2.2 ∧ (r, fun _ => 0) ∈ (s.1 j).own) ∧
      ∀ G, ((calls (H.map fun j => .inl (.opn j r))).run (two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH tc))) ad)
        ((fun _ => {}), (((fun _ => none, fun _ => none), ()), []))).E G = G ((), s) := by
  obtain ⟨s, -, a, -, run⟩ := calls_each
    (st := two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH tc))) ad) (fun s => Blank K s.2.1 ∧ ∀ j, Good (fun _ _ => 0) (s.1 j).sh)
    (fun s j => (j, r, fun _ => 0) ∈ s.2.2 ∧ (r, fun _ => 0) ∈ (s.1 j).own) (fun j => .inl (.opn j r)) H
    (fun ⟨ps, u, T⟩ j m z => by
      obtain ⟨c', u', a1, a2, -, -, e⟩ := (deal_gives (S := S) B.cor j).readAll r.G z.1 (z.2 j)
      refine ⟨.inl (.bit true), (put ps j { ps j with sh := c', own := (r, fun _ => 0) :: (ps j).own }, u', (j, r, fun _ => 0) :: T),
        ⟨a1, fun k => ?_⟩, ⟨List.mem_cons_self, ?_⟩, fun k x => ⟨List.mem_cons_of_mem _ x.1, ?_⟩, fun G => ?_⟩
      · by_cases x : k = j
        · subst x; dsimp only; rw [put_self]; exact a2
        · dsimp only; rw [put_ne _ _ x]; exact z.2 k
      · dsimp only; rw [put_self]; exact List.mem_cons_self
      · by_cases y : k = j
        · subst y; dsimp only; rw [put_self]; exact List.mem_cons_of_mem _ x.2
        · dsimp only; rw [put_ne _ _ y]; exact x.2
      · dsimp only at e
        simp only [two, wrap, paH, onCall, who, E_map, E_run_map, if_pos (And.intro (ok.1 j m).1 (And.intro (ok.1 j m).2 (And.intro ok.2.1 ok.2.2.1))),
          E_run_bind, E_bothL]
        simp only [e, if_true, E_run_map, E_bothR, E_call, tgH_send, E_pure, ent_zero ok.2.2.2 j a2])
    ((fun _ => {}), (((fun _ => none, fun _ => none), ()), [])) ⟨⟨nofun, fun _ => rfl⟩, fun _ => nofun⟩
  exact ⟨s, a, run⟩
theorem delivers (tc : Pt → Bool) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H) {e : Pt → R → O}
    (h0 : e i = fun _ => 0) (hc : ∃ v, S.Code (S.com i) r.W e v)
    (ht : ∀ j ∈ r.W, j ≠ i → tc j = true ∨ (j ∈ H ∧ e j = fun _ => 0)) (t : BB Unit O → Bool) :
    ((thenTest (askThen H r [(i, r, e)]) (.get i r) t).out
      (engineT S B tc ((deal S B.cor 0).on (const Pt 0))).sys).E ind = ind (t (.val (some (S.value (S.com i) r.W e)))) := by
  obtain ⟨⟨ps, u, T⟩, a, run⟩ := all_ask (S := S) tc ok (onAdv (paN S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH tc))
    (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA))
  have tg : ∀ j ∈ r.W.filter (· ≠ i), tc j = true ∨ (j, r, e j) ∈ T := fun j m =>
    (ht j (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)).imp id fun x => by rw [x.2]; exact (a j x.1).1
  have own : (r, e i) ∈ (ps i).own := by rw [h0]; exact (a i hi).2
  have fin : ((thenTest (askThen H r [(i, r, e)]) (.get i r) t).run (sysT S B tc)
      ((fun _ => {}), (((fun _ => none, fun _ => none), ()), []))).E (fun x => ind x.1) =
      ind (t (.val (some (S.value (S.com i) r.W e)))) := by
    rw [thenTest, askThen, E_run_bind, E_run_bind, sysT, run]
    simp only [List.map_cons, List.map_nil, calls, E_ask, E_ret, two, onAdv, wrap, paN, paH, onCall, who, (ok.1 i hi).1, onList,
      Bool.false_eq_true, if_false, E_map, E_run_map, if_pos (And.intro own hc), E_bothR, E_checkEach, eq_true tg, decide_true, if_true,
      put_self]
    simp [lookup]
  rw [E_out, sysT_eq]
  exact (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans fin)))))
theorem value_eq {c : Nat} {W : List Pt} {e : Pt → R → O} {v : O} (hQ : S.Quorum (fun _ => false) (· = W)) (hW : ∀ j ∈ W, S.com j = c)
    (hc : S.Code c W e v) : S.value c W e = v := by
  obtain ⟨k, hk, Bs, a, hB, ha⟩ := hQ W rfl
  have ex : ∃ v, S.Code c W e v := ⟨v, hc⟩
  obtain ⟨ρ', h'⟩ := choose_spec ex
  obtain ⟨ρ, h⟩ := hc
  simp only [Par.value, ex, dite_true]
  rw [← ha.row (choose ex) ρ', ← ha.row v ρ]
  exact msum_congr fun b hb => by
    have := (hk _ (hB b hb).1).symm.trans (hW _ (hB b hb).1)
    rw [this, ← h' b.1 (hB b hb).1 b.2 (hB b hb).2.2, h b.1 (hB b hb).1 b.2 (hB b hb).2.2]

section
variable {δ : Rat} (h0 : B.x0 = 0) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
include h0 ok hi
theorem false_value (tc : Pt → Bool) {e : Pt → R → O} {v : O} (hv : v ≠ 0) (hQ : S.Quorum (fun _ => false) (· = r.W))
    (hW : ∀ j ∈ r.W, S.com j = S.com i) (hc : S.Code (S.com i) r.W e v) (he : e i = fun _ => 0)
    (ht : ∀ j ∈ r.W, j ≠ i → tc j = true ∨ (j ∈ H ∧ e j = fun _ => 0)) {τ}
    (h : Realizes δ (engineT (L := L) S B tc ((deal S B.cor B.x0).on (const Pt B.x0))) τ ((box B).on (const Pt B.x0))) : 1 ≤ δ := by
  have := false_le h (askThen H r [(i, r, e)]) i r
  rw [h0, delivers tc ok hi he ⟨v, hc⟩ ht, value_eq hQ hW hc, ok.2.2.2.zero] at this
  simpa [isOther, hv] using this
/-- **The honest shares have to determine the value.** If a sharing of v ≠ 0 vanishes on the rows of the honest members H of W,
openings on a source of zeros deliver v, and every simulator errs by 1. -/
theorem quorum_needed (hH : ∀ j ∈ r.W, B.cor j = false → j ∈ H) {e : Pt → R → O} {v : O} (hv : v ≠ 0)
    (hQ : S.Quorum (fun _ => false) (· = r.W)) (hW : ∀ j ∈ r.W, S.com j = S.com i) (hc : S.Code (S.com i) r.W e v)
    (he : ∀ j ∈ H, e j = fun _ => 0) {τ}
    (h : Realizes δ (engine (L := L) S B ((deal S B.cor B.x0).on (const Pt B.x0))) τ ((box B).on (const Pt B.x0))) : 1 ≤ δ :=
  false_value h0 ok hi B.cor hv hQ hW hc (he i hi) (fun j m _ => by
    cases x : B.cor j with
    | true => exact .inl rfl
    | false => exact .inr ⟨hH j m x, he j (hH j m x)⟩) h
end

/-- The party tests that it made the request, but not that its own opening share is unchanged. -/
noncomputable def careless (S : Par Pt R K) (B : BoxPar Pt X O) (s : Pt → St Pt R Pb L X O) :
    Dlv Pt R L X O → Prog (LH Pt R L X O) (LB Pb R X) (Bool × (Pt → St Pt R Pb L X O))
  | (i, r, e) => if B.cor i = false ∧ (∃ y, (r, y) ∈ (s i).own) ∧ ∃ v, S.Code (S.com i) r.W e v then
      (inR (checkEach (fun j => (r, e j)) (r.W.filter (· ≠ i)))).map fun b =>
        (b, if b then put s i { s i with got := (r, S.value (S.com i) r.W e) :: (s i).got } else s)
    else .ret (false, s)
/-- **The MPC layer without the test of the own opening share.** -/
noncomputable def unowned (S : Par Pt R K) (B : BoxPar Pt X O) (Y : Src Pt Pb (R → X) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (⟨_, fun _ => {}, paH S B, careless S B⟩ : Proto _ _ _ _ _ _).on (Y.par (tags B.cor (Msg Pt R L X O)))
theorem own_needed {δ : Rat} (h0 : B.x0 = 0) {r : Req Pt L X O} {H : List Pt} (ok : May K B r H) {i : Pt} (hi : i ∈ H)
    (hH : ∀ j ∈ r.W, B.cor j = false → j ∈ H) {e : Pt → R → O} {v : O} (hv : v ≠ 0) (hQ : S.Quorum (fun _ => false) (· = r.W))
    (hW : ∀ j ∈ r.W, S.com j = S.com i) (hc : S.Code (S.com i) r.W e v) (he : ∀ j ∈ H, j ≠ i → e j = fun _ => 0) {τ}
    (h : Realizes δ (unowned (L := L) S B ((deal S B.cor B.x0).on (const Pt B.x0))) τ ((box B).on (const Pt B.x0))) : 1 ≤ δ := by
  let ad := onAdv (careless (L := L) S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))
    (both (onAdv (dlN Unit S B.cor 0) (cH Pt 0) cA) tgA)
  obtain ⟨⟨ps, u, T⟩, a, run⟩ := all_ask (S := S) B.cor ok ad
  have tg : ∀ j ∈ r.W.filter (· ≠ i), B.cor j = true ∨ (j, r, e j) ∈ T := fun j m => by
    cases c : B.cor j with
    | true => exact .inl rfl
    | false =>
      have := hH j (List.mem_filter.1 m).1 c
      rw [he j this (by simpa using (List.mem_filter.1 m).2)]; exact .inr (a j this).1
  have ts : B.cor i = false ∧ (∃ y, (r, y) ∈ (ps i).own) ∧ ∃ v, S.Code (S.com i) r.W e v := ⟨(ok.1 i hi).1, ⟨_, (a i hi).2⟩, v, hc⟩
  have fin : ((thenTest (askThen H r [(i, r, e)]) (.get i r) (isOther 0)).run
      (two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))) ad)
      ((fun _ => {}), (((fun _ => none, fun _ => none), ()), []))).E (fun x => ind x.1) = 1 := by
    rw [thenTest, askThen, E_run_bind, E_run_bind, run]
    simp only [List.map_cons, List.map_nil, calls, E_ask, E_ret, two, ad, onAdv, wrap, careless, paH, onCall, who, E_map, E_run_map,
      if_pos ts, E_bothR, E_checkEach, eq_true tg, decide_true, if_true, put_self, value_eq hQ hW hc]
    simp [lookup, isOther, hv]
  have st : (unowned (L := L) S B ((deal S B.cor 0).on (const Pt 0))).sys.step =
      two (wrap (paH S B) (both (wrap (dlH S B.cor 0) (cH Pt 0)) (tgH B.cor))) ad := by
    funext s q
    rcases q with q | (q | ((q | q) | q)) <;> rfl
  refine Rat.le_trans (le_of_eq' ?_) (false_le h (askThen H r [(i, r, e)]) i r)
  rw [h0, E_out, st, ok.2.2.2.zero]
  exact ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans
    ((E_pure _ _).trans fin)))))).symm

section shamir
variable {F : Type} [Field F] [Mod F X] [Mod F O] {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → F} {bad : Nat → List Pt}
/-- The sharing of v whose polynomial vanishes at the points of H. -/
noncomputable def through (pt inv : Pt → F) (H : List Pt) (v : O) : Pt → Pt → O := fun j _ => Mod.smul (vanish inv H (pt j)) v
theorem through_code (c : Nat) {H : List Pt} (hH : H.length ≤ deg c) (W : List Pt) (v : O) :
    (shamir com deg pt inv bad).Code c W (through pt inv H v) v :=
  ⟨fun j => Mod.smul (coef inv H j) v, fun _ _ k hk => by
    obtain rfl := List.mem_singleton.1 hk
    simp only [through, Par.row, shamir, ← (coef_spec inv H (pt k) _ hH).2, Mod.add_smul, ksum_smul, Mod.mul_smul]⟩
theorem through_zero (hu : ∀ i, inv i * pt i = 1) {H : List Pt} {j : Pt} (m : j ∈ H) (v : O) : through pt inv H v j = fun _ => 0 :=
  funext fun _ => by rw [through, vanish_mem m (hu j), Mod.zero_smul]
theorem all_recover (hd : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {W : List Pt} {c : Nat} (hn : W.Nodup)
    (hW : ∀ j ∈ W, com j = c) (hl : deg c + 1 ≤ W.length) : (shamir com deg pt inv bad).Quorum (fun _ => false) (· = W) :=
  shamir_quorum hd fun _ e => by
    subst e; exact ⟨hn, c, hW, by rw [(List.filter_eq_self (p := fun _ => !false)).2 fun _ _ => rfl]; exact hl⟩
variable {δ : Rat} {B : BoxPar Pt X O} (h0 : B.x0 = 0) (hu : ∀ i, inv i * pt i = 1)
  (hd : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1) {r : Req Pt L X O} {c : Nat} (hn : r.W.Nodup)
  (hW : ∀ j ∈ r.W, com j = c) (hl : deg c + 1 ≤ r.W.length) (hq : B.Q r.W) (ha : B.adm r.G r.fn) (hr : Lin F r.G r.fn)
  {v : O} (hv : v ≠ 0) {i : Pt} (hi : i ∈ r.W) (hc : B.cor i = false)
include h0 hu hd hn hW hl hq ha hr hv hi hc
/-- **Shamir openings of degree f in a set with at most f honest members realize nothing**, as among 2f parties of which f are
corrupt: an honest member gets a false value. -/
theorem shamir_few (few : (r.W.filter fun j => !B.cor j).length ≤ deg c) {τ}
    (h : Realizes δ (engine (L := L) (shamir com deg pt inv bad) B ((deal (shamir com deg pt inv bad) B.cor B.x0).on (const Pt B.x0)))
      τ ((box B).on (const Pt B.x0))) : 1 ≤ δ :=
  have mem : ∀ j ∈ r.W, B.cor j = false → j ∈ r.W.filter fun j => !B.cor j := fun j m x => List.mem_filter.2 ⟨m, by simp [x]⟩
  quorum_needed h0 ⟨fun j m => ⟨by simpa using (List.mem_filter.1 m).2, (List.mem_filter.1 m).1⟩, hq, ha, hr⟩ (mem i hi hc) mem hv
    (all_recover hd hn hW hl) (fun j m => (hW j m).trans (hW i hi).symm)
    (through_code _ (by rw [show (shamir com deg pt inv bad).com i = c from hW i hi]; exact few) _ v)
    (fun _ m => through_zero hu m v) h
/-- **Shamir openings of degree at least 1 without tags realize nothing**, for sets of any size and even with no corrupt party:
an honest member gets a false value. -/
theorem shamir_untagged (one : 1 ≤ deg c) {τ}
    (h : Realizes δ (untagged (L := L) (shamir com deg pt inv bad) B ((deal (shamir com deg pt inv bad) B.cor B.x0).on (const Pt B.x0)))
      τ ((box B).on (const Pt B.x0))) : 1 ≤ δ :=
  false_value h0 (H := [i]) ⟨fun j m => by rw [List.mem_singleton.1 m]; exact ⟨hc, hi⟩, hq, ha, hr⟩ List.mem_cons_self _ hv
    (all_recover hd hn hW hl) (fun j m => (hW j m).trans (hW i hi).symm)
    (through_code _ (H := [i]) (by rw [show (shamir com deg pt inv bad).com i = c from hW i hi]; exact one) _ v)
    (through_zero hu List.mem_cons_self v) (fun _ _ _ => .inl rfl) h
/-- **Shamir openings of degree f among 2f + 1 parties with f corrupt realize nothing without the test of the own opening share.** -/
theorem shamir_unowned (few : (r.W.filter fun j => !B.cor j).length ≤ deg c + 1) {τ}
    (h : Realizes δ (unowned (L := L) (shamir com deg pt inv bad) B ((deal (shamir com deg pt inv bad) B.cor B.x0).on (const Pt B.x0)))
      τ ((box B).on (const Pt B.x0))) : 1 ≤ δ :=
  have mem : ∀ j ∈ r.W, B.cor j = false → j ∈ r.W.filter fun j => !B.cor j := fun j m x => List.mem_filter.2 ⟨m, by simp [x]⟩
  own_needed h0 ⟨fun j m => ⟨by simpa using (List.mem_filter.1 m).2, (List.mem_filter.1 m).1⟩, hq, ha, hr⟩ (mem i hi hc) mem hv
    (all_recover hd hn hW hl) (fun j m => (hW j m).trans (hW i hi).symm)
    (through_code _ (H := (r.W.filter fun j => !B.cor j).erase i) (by
      rw [show (shamir com deg pt inv bad).com i = c from hW i hi, List.length_erase_of_mem (mem i hi hc)]; omega) _ v)
    (fun _ m ne => through_zero hu ((List.mem_erase_of_ne ne).2 m) v) h
end shamir

end Frm.Lss
