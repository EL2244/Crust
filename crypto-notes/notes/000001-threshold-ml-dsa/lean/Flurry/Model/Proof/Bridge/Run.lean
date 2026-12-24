import Flurry.Model.Proof.Bridge.CarriesAt
import Flurry.Model.Proof.BridgeValues
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Verify
import Flurry.Proof.StrongRead
/-! # CarriesAt: the attacker against the model's steps wins no more often than its lift against the game -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
variable {W : Scene}

theorem bind_true {γ : Type} (μ : PMF γ) (k : γ → PMF Prop) : (μ.bind k) True = mean μ fun r => k r True := by
  rw [PMF.bind_apply]; rfl

/-- The model's side after the run: the verifier's tests and the event. -/
def finL (lh : Dig) (a : Rho × Mat) (f : Tables) (o : GameTables W) {w : ℕ} (r : Claimed w × Table W) : ENNReal :=
  fixed (both f o) (do
    let ok ← each r.1.m fun i => verify (fun y => call (Sum.inl (Point.h y))) r.1.pk r.1.msg (r.1.sig i)
    pure (Won lh a r.1 (∀ i, ok i) r.2 ∧ ¬ r.2.Clash)) True

theorem left_eq (lh : Dig) (f : Tables) (o : GameTables W) (a : Rho × Mat) (p : Seat W → Seat W → Tag) {w : ℕ}
    (ℬ : Attacker W w) :
    fixed (both f o) (played lh (fun won T => won ∧ ¬ T.Clash) a p ℬ) True =
      mean (lawWith (fun x T => fixed (both f o) (host lh a (ideal p) noted x T)) (ℬ a.1 a.2) Table.empty)
        (finL lh a f o) := by
  simp only [played, fixed_bindM, Common.fixed_serve, bind_true]
  congr 1; funext r; simp only [finL, fixed_bindM, bind_true]

/-- The game's side after the run: the verifier's tests and the event Beyond. -/
def finR (a : Rho × Mat) (o : GameTables W) {w : ℕ} (r : Claimed w × Notes × Mem W.G × Secrets W.G) : ENNReal :=
  fixed o (do
    let (rr, s') ← Strong.readingAll (real a.2) a.2 (fun x ok _ m _ => Strong.Beyond x ok m) a.1
      (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ : Strong.Many W.G w) r.2.2.2
    pure (rr r.2.2.1 s')) True
/-- The game's host below the wrapper, on the notes, the game's state and the secrets. -/
def hostR (lh : Dig) (a : Rho × Mat) (o : GameTables W) (x : Move W) (u : Notes × Mem W.G × Secrets W.G) :
    PMF (x.Reply × Notes × Mem W.G × Secrets W.G) :=
  (fixed o (((sim lh x).run u.1).serve (under lh a noted) u.2)).map fun r => (r.1.1, r.1.2, r.2)

theorem right_eq (lh : Dig) (o : GameTables W) (a : Rho × Mat) (p : Seat W → Seat W → Tag) {w : ℕ} (ℬ : Attacker W w) :
    fixed o (gameAt a p (lift lh ℬ)) True =
      mean (lawWith (hostR lh a o) (ℬ a.1 a.2) (⟨0, fun _ => none⟩, Mem.empty, ⟨(pairKey · p), 0, 0, 0⟩)) (finR a o) := by
  unfold gameAt
  rw [lift_eq]
  simp only [liftRun, Common.serve_map, Common.serve_via, Common.serve_serve_pair, fixed_bindM]
  have hk : (fun x u => fixed o ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve (fun x s =>
      Prog.serve (fun x => OptionT.run (step (real a.2) a.1 a.2 x)) (upCall x) s) (OptionT.run (sim lh x) u.1) u.2)) =
      hostR lh a o := by
    funext x u
    rw [hostR, Flurry.fx_map, Common.fixed_serve, Common.fixed_serve]
    congr 2; funext q t; exact under_eq lh a o q t
  rw [Flurry.fx_map, Flurry.fx_map, Common.fixed_serve, hk, PMF.map_comp, PMF.bind_map, bind_true]
  congr 1; funext r
  simp only [finR, fixed_bindM, Function.comp]

theorem coupled_mono_supp {α β : Type} {Rel Rel' : α → β → Prop} {k ε : ENNReal} {p : PMF α} {p' : PMF β}
    (c : Coupled Rel k ε p p') (h : ∀ a ∈ p.support, ∀ b, Rel a b → Rel' a b) : Coupled Rel' k ε p p' := by
  intro F F' h1 hF
  have e : mean p F = mean p (fun a => if a ∈ p.support then F a else 0) := by
    unfold mean; refine tsum_congr fun a => ?_
    by_cases ha : a ∈ p.support
    · simp only [ha, if_true]
    · simp only [ha, if_false, mul_zero, (PMF.apply_eq_zero_iff p a).2 ha, zero_mul]
  rw [e]
  refine c _ F' (fun a => ?_) fun a b r => ?_
  · split_ifs; exacts [h1 a, zero_le_one]
  · split_ifs with ha
    · exact hF a b (h a ha b r)
    · exact bot_le

/-- All per-step claims. -/
def Steps (W : Scene) : Prop := Passes W ∧ Offers W ∧ Opens W ∧ Finishes W ∧ Enters W ∧ Gives W ∧ Takes W ∧ Commits W ∧
  Reveals W ∧ Answers W
/-- Each move's claim, from the claims on steps. -/
theorem simulates_of (hs : Steps W) : ∀ x : Move W, Simulates x
  | .g x => hs.1.1 x | .h y => hs.1.2.1 y | .name i p => hs.1.2.2 i p | .offer i => hs.2.1 i
  | .open i κ req mk τ => hs.2.2.1 i κ req mk τ | .finish i κ req => hs.2.2.2.1 i κ req
  | .enter i x ds e tag τ => hs.2.2.2.2.1 i x ds e tag τ | .give i κ req tk am => hs.2.2.2.2.2.1 i κ req tk am
  | .take i κ req => hs.2.2.2.2.2.2.1 i κ req | .commit i κ => hs.2.2.2.2.2.2.2.1 i κ
  | .reveal i κ n req ctx M => hs.2.2.2.2.2.2.2.2.1 i κ n req ctx M | .answer i κ n ops => hs.2.2.2.2.2.2.2.2.2 i κ n ops

theorem finL_le_one (lh : Dig) (a : Rho × Mat) (f : Tables) (o : GameTables W) {w : ℕ} (r : Claimed w × Table W) :
    finL lh a f o r ≤ 1 := PMF.coe_le_one _ _

theorem finL_bad (lh : Dig) (a : Rho × Mat) (f : Tables) (o : GameTables W) {w : ℕ} (r : Claimed w × Table W)
    (b : Bad r.2) : finL lh a f o r = 0 := by
  simp only [finL, fixed_bindM, bind_true]
  refine (ENNReal.tsum_eq_zero.2 fun ok => ?_)
  simp [b.1]


open Flurry.Strong (Yields okBy allBy pointsBy passBy) in
/-- Fixed answers: a program's known result. -/
theorem yields_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) :
    Yields fun α (p : Prog Z V α) a => fixed g p = .pure a where
  pure _ _ := rfl
  bind _ _ p f a b hp hf := by rw [fixed_bindM, hp, PMF.pure_bind]; exact hf

open Flurry.Strong (Yields okBy allBy pointsBy passBy) in
theorem finL_eq (lh : Dig) (a : Rho × Mat) (f : Tables) (o : GameTables W) {w : ℕ} (r : Claimed w × Table W) :
    finL lh a f o r = PMF.pure (Won lh a r.1 (∀ i, okBy (fun y => f (.h y)) r.1.pk r.1.msg (r.1.sig i)) r.2 ∧ ¬ r.2.Clash) True := by
  have hY := yields_fixed (both f o)
  have e := hY.each (f := fun i => verify (fun y => call (Sum.inl (Point.h y))) r.1.pk r.1.msg (r.1.sig i))
    fun i => hY.verify (hash := fun y => call (Sum.inl (Point.h y))) (F := fun y => f (.h y)) (fun y => rfl) _ _ _
  unfold finL
  rw [fixed_bindM, e, PMF.pure_bind]; rfl

open Flurry.Strong (Yields okBy allBy pointsBy passBy) in
theorem finR_eq (a : Rho × Mat) (o : GameTables W) {w : ℕ} (r : Claimed w × Notes × Mem W.G × Secrets W.G) :
    finR a o r = PMF.pure (Strong.Beyond (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ : Strong.Many W.G w)
      (allBy (fun y => o (.inl y)) a.1 a.2 (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ : Strong.Many W.G w))
      r.2.2.1) True := by
  have hF : ∀ y, Flurry.Strong.Gives o (fun _ => True) _ ((real (G := W.G) a.2).callH y) (o (.inl y)) :=
    Flurry.Strong.gives_fips (fun y s _ => rfl) (fun _ _ _ _ => trivial)
  obtain ⟨s', -, e⟩ := Flurry.Strong.gives_readingAll hF a.2 (fun x ok _ m _ => Strong.Beyond x ok m) a.1
    (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ : Strong.Many W.G w) r.2.2.2 trivial
  unfold finR
  rw [fixed_bindM, e, PMF.pure_bind]; rfl

/-! ## From the model's win to the game's event -/

theorem quorum_bytes (ok : W.Ok) {D : List ℕ} (h : Quorum W.L D) : D.length < 256 ∧ ∀ j ∈ D, j < 256 := by
  have hn : W.L.n ≤ 128 := ok.1.2.2.1
  refine ⟨?_, fun j hj => by have := (h.2.2 j hj).2; omega⟩
  have nd : D.Nodup := h.2.1.nodup
  have sub : D.toFinset ⊆ Finset.Icc 1 W.L.n := fun j hj => by
    have := h.2.2 j (List.mem_toFinset.1 hj); simpa using this
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, Nat.card_Icc] at this
  omega

theorem setBytes_inj {D D' : List ℕ} {r r' : Bytes} (hD : D.length < 256 ∧ ∀ j ∈ D, j < 256)
    (hD' : D'.length < 256 ∧ ∀ j ∈ D', j < 256) (h : setBytes D ++ r = setBytes D' ++ r') : D = D' ∧ r = r' := by
  simp only [setBytes, Nilas.le, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.append_assoc] at h
  have h0 := List.head_eq_of_cons_eq h
  have hl : D.length = D'.length := by
    have := congrArg Fin.val h0; simp only [Fin.val_ofNat, Fin.val_zero, pow_zero, Nat.div_one] at this
    rwa [Nat.mod_eq_of_lt hD.1, Nat.mod_eq_of_lt hD'.1] at this
  have h1 := List.tail_eq_of_cons_eq h
  obtain ⟨hm, hr⟩ := List.append_inj h1 (by simp [hl])
  refine ⟨List.ext_getElem hl fun k h1 h2 => ?_, hr⟩
  have := congrArg (fun l : Bytes => (l[k]?).map Fin.val) hm
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
    Fin.val_ofNat, Option.some_inj] at this
  rwa [Nat.mod_eq_of_lt (hD.2 _ (List.getElem_mem h1)), Nat.mod_eq_of_lt (hD'.2 _ (List.getElem_mem h2))] at this

theorem encode_length (k : PK) : k.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack, List.length_ofFn]

theorem toVouch_of_statement (ok : W.Ok) (lh : Dig) {x y : Head} (h : y.statement lh = x.statement lh)
    (hy : Quorum W.L y.D) (hx : Quorum W.L x.D) (hpy : y.pk.length = 1952) (hpx : x.pk.length = 1952) :
    toVouch W y = toVouch W x := by
  simp only [Head.statement, Head.bytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  obtain ⟨hD, h⟩ := setBytes_inj (quorum_bytes ok hy) (quorum_bytes ok hx) h
  obtain ⟨hk, h⟩ := List.append_inj h (by simp)
  obtain ⟨hp, ht⟩ := List.append_inj h (by rw [hpy, hpx])
  have hk' : y.kid = x.kid := List.ofFn_injective hk
  simp only [toVouch, hD, hk', hp, ht]

theorem seats_inj {D D' : List ℕ} (hD : Quorum W.L D) (hD' : Quorum W.L D') (h : seats W D = seats W D') : D = D' := by
  have mem : ∀ x, x ∈ D ↔ x ∈ D' := by
    have key : ∀ {E E' : List ℕ}, Quorum W.L E → seats W E = seats W E' → ∀ x ∈ E, x ∈ E' := by
      intro E E' hE he x hx
      have b := hE.2.2 x hx
      let j : Seat W := ⟨x - 1, by have : W.L.n = W.G.N := rfl; omega⟩
      have hj : num j = x := by simp [num, j]; omega
      have : j ∈ seats W E := by simp [seats, hj, hx]
      rw [he] at this
      simpa [seats, hj] using this
    exact fun x => ⟨key hD h x, key hD' h.symm x⟩
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) hD.2.1 hD'.2.1
    ((List.perm_ext_iff_of_nodup hD.2.1.nodup hD'.2.1.nodup).2 mem)

theorem byParty_inj {D : List ℕ} (hD : Quorum W.L D) {ds ds' : List Dig} (hl : ds.length = D.length)
    (hl' : ds'.length = D.length) (h : byParty W D ds = byParty W D ds') : ds = ds' := by
  refine List.ext_getElem (hl.trans hl'.symm) fun k h1 h2 => ?_
  have hk : k < D.length := hl ▸ h1
  have b := hD.2.2 D[k] (List.getElem_mem hk)
  let j : Seat W := ⟨D[k] - 1, by have : W.L.n = W.G.N := rfl; omega⟩
  have hj : num j = D[k] := by simp [num, j]; omega
  have e := congrFun h j
  simp only [byParty, hj, List.getElem_mem hk, if_true, hD.2.1.nodup.idxOf_getElem k hk] at e
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using e

theorem request_inj {c c' : Content} (hc : Quorum W.L c.S ∧ c.ds.length = c.S.length ∧ ∀ i, c.sum i < 2 ^ 23)
    (hc' : Quorum W.L c'.S ∧ c'.ds.length = c'.S.length ∧ ∀ i, c'.sum i < 2 ^ 23) (h : c.request W = c'.request W) :
    c = c' := by
  simp only [Content.request, Flurry.Request.mk.injEq] at h
  obtain ⟨hk, hm, hs, hS, hL, hsum⟩ := h
  have eS : c.S = c'.S := seats_inj hc.1 hc'.1 hS
  have eds : c.ds = c'.ds := byParty_inj hc.1 hc.2.1 (eS ▸ hc'.2.1) (by rw [hL, eS])
  have esalt : c.salt = c'.salt := List.ofFn_injective hs
  have esum : c.sum = c'.sum := funext fun i => by
    have := congrArg (fun v : Cover => ((v i).2).val) hsum
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (hc.2.2 i), Nat.mod_eq_of_lt (hc'.2.2 i)] at this
  cases c; cases c'; simp_all

/-- What Rel asks of a content that a Reveal bound. -/
def Good (W : Scene) (c : Content) : Prop := Quorum W.L c.S ∧ c.ds.length = c.S.length ∧ ∀ i, c.sum i < 2 ^ 23

theorem complete_le (ok : W.Ok) {lh : Dig} {a : Rho × Mat} {pair : Pairing W} {H : Bytes → Out} {T : Table W} {N : Notes}
    {m : Mem W.G} {s : Secrets W.G} (rel : Rel lh a pair H T N m s) (r : Vouch W.G) (msg : Bytes) :
    (Flurry.complete m r msg).encard ≤ (T.complete (spoken lh r) msg).encard := by
  classical
  let φ : Flurry.Request W.G → Content := fun ct =>
    if h : ∃ c : Content, c.request W = ct ∧ Good W c then h.choose else ⟨0, [], [], [], 0, 0⟩
  -- an honest signer of each complete request, and its content
  have found : ∀ ct ∈ Flurry.complete m r msg, ∃ c : Content, c.request W = ct ∧ Good W c := by
    intro ct hct
    obtain ⟨-, ⟨i, hi⟩, hall⟩ := hct
    have hr := hall i hi
    obtain ⟨c, -, e, g1, g2, g3⟩ := rel.revealed _ hr
    exact ⟨c, e.symm, g1, g2, g3⟩
  have hφ : ∀ ct ∈ Flurry.complete m r msg, (φ ct).request W = ct ∧ Good W (φ ct) := by
    intro ct hct
    have h := found ct hct
    simp only [φ, dif_pos h]
    exact h.choose_spec
  refine Set.encard_le_encard_of_injOn (f := φ) (fun ct hct => ?_) (fun ct hct ct' hct' e => ?_)
  · obtain ⟨er, g⟩ := hφ ct hct
    refine ⟨g.1, ?_, fun j hj hjC => ?_⟩
    · obtain ⟨i, hi⟩ := hct.2.1
      rw [← er] at hi
      exact ⟨i, by simpa [Content.request, seats] using (Finset.mem_sdiff.1 hi).1, (Finset.mem_sdiff.1 hi).2⟩
    have hjS : j ∈ ct.S := by rw [← er]; simpa [Content.request, seats] using hj
    have hr := hct.2.2 j (Finset.mem_sdiff.2 ⟨hjS, hjC⟩)
    obtain ⟨c, hc, e, g1, g2, g3⟩ := rel.revealed _ hr
    have : c = φ ct := request_inj ⟨g1, g2, g3⟩ g (e.symm.trans er.symm)
    rw [← this]; exact hc
  · rw [← (hφ ct hct).1, ← (hφ ct' hct').1, e]

theorem agree_hash {lh : Dig} {f : Tables} {o : GameTables W} (ag : Agree lh f o) (y : Bytes) : f (.h y) = o (.inl y) := by
  have e : PMF.pure (o (.inl y)) = PMF.pure (f (.h y)) := ag (.h y) trivial
  simpa using (congrArg PMF.support e).symm

open Flurry.Strong (okBy allBy passBy) in
theorem won_beyond (ok : W.Ok) {lh : Dig} {a : Rho × Mat} {p : Seat W → Seat W → Tag} {f : Tables} {o : GameTables W}
    (ag : Agree lh f o) {w : ℕ} (c : Claimed w) (T : Table W) (u : Notes × Mem W.G × Secrets W.G)
    (rel : Rel lh a (ideal p) (fun y => o (.inl y)) T u.1 u.2.1 u.2.2)
    (hw : Won lh a c (∀ i, okBy (fun y => f (.h y)) c.pk c.msg (c.sig i)) T) :
    Strong.Beyond (⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩ : Strong.Many W.G w)
      (allBy (fun y => o (.inl y)) a.1 a.2 (⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩ : Strong.Many W.G w)) u.2.1 := by
  obtain ⟨hok, hinj, hpk, hrho, hq, ⟨y, hy, hst⟩, hcard⟩ := hw
  have hH : (fun y => f (.h y)) = fun y => o (.inl y) := funext (agree_hash ag)
  obtain ⟨⟨j, -, hj⟩, hqy, hpky⟩ := rel.vouched y hy
  have ev : toVouch W y.2 = toVouch W c.head :=
    toVouch_of_statement ok lh hst hqy hq hpky (by rw [hpk]; exact encode_length _)
  refine ⟨⟨j, ev ▸ hj⟩, ⟨fun i => ?_, hinj, hpk, hrho⟩, ?_⟩
  · show okBy _ c.pk c.msg (c.sig i); rw [← hH]; exact hok i
  · exact lt_of_le_of_lt (complete_le ok rel (toVouch W c.head) c.msg) (by rwa [spoken_toVouch lh hq])

theorem fin_le (ok : W.Ok) (lh : Dig) (a : Rho × Mat) (p : Seat W → Seat W → Tag) (f : Tables) (o : GameTables W)
    (ag : Agree lh f o) {w : ℕ} (r : Claimed w × Table W) (u : Notes × Mem W.G × Secrets W.G)
    (rel : Rel lh a (ideal p) (fun y => o (.inl y)) r.2 u.1 u.2.1 u.2.2) :
    finL lh a f o r ≤ finR a o (r.1, u) := by
  rw [finL_eq, finR_eq]
  by_cases hw : Won lh a r.1 (∀ i, Flurry.Strong.okBy (fun y => f (.h y)) r.1.pk r.1.msg (r.1.sig i)) r.2 ∧ ¬ r.2.Clash
  · have hb := won_beyond ok ag r.1 r.2 u rel hw.1
    have e : (Strong.Beyond (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ : Strong.Many W.G w)
      (Flurry.Strong.allBy (fun y => o (.inl y)) a.1 a.2 (⟨toVouch W r.1.head, r.1.pk, r.1.msg, r.1.m, r.1.few, r.1.sig⟩ :
        Strong.Many W.G w)) (r.1, u).2.2.1) = True := propext ⟨fun _ => trivial, fun _ => hb⟩
    rw [e]; simp only [PMF.pure_apply]; split_ifs <;> simp
  · have e : (Won lh a r.1 (∀ i, Flurry.Strong.okBy (fun y => f (.h y)) r.1.pk r.1.msg (r.1.sig i)) r.2 ∧ ¬ r.2.Clash) = False :=
      propext ⟨hw, False.elim⟩
    rw [e]; simp

theorem carriesAt_of (ok : W.Ok) (h0 : Starts W) (hs : Steps W) : CarriesAt W := by
  intro lh f o ag a p w ℬ
  rw [left_eq, right_eq]
  have stays : ∀ x T, Bad T → ∀ r ∈ (fixed (both f o) (host lh a (ideal p) noted x T)).support, Bad r.2 :=
    fun x T b r hr => b.grows (host_grows lh a (ideal p) noted f o x T r hr)
  have hh : ∀ x T u, Rel lh a (ideal p) (fun y => o (.inl y)) T u.1 u.2.1 u.2.2 →
      Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel lh a (ideal p) (fun y => o (.inl y)) r.2 r'.2.1 r'.2.2.1 r'.2.2.2))
        1 0 (fixed (both f o) (host lh a (ideal p) noted x T)) (hostR lh a o x u) := by
    intro x T u rel
    have c := simulates_of hs x lh a (ideal p) noted f o ag T u.1 u.2.1 u.2.2 rel
    have c' := Coupled.map (f := id) (g := fun (r : (x.Reply × Notes) × Mem W.G × Secrets W.G) => (r.1.1, r.1.2, r.2))
      (Rel := fun (r : x.Reply × Table W) (r' : x.Reply × Notes × Mem W.G × Secrets W.G) =>
        r.2.Clash ∨ (r.1 = r'.1 ∧ Rel lh a (ideal p) (fun y => o (.inl y)) r.2 r'.2.1 r'.2.2.1 r'.2.2.2)) c
    rw [PMF.map_id] at c'
    refine coupled_mono_supp c' fun r hr r' h => ?_
    rcases h with h | h
    · exact .inl ⟨h, (host_grows lh a (ideal p) noted f o x T r hr).2 fun n hn => (rel.fresh n hn).2.1⟩
    · exact .inr h
  let u0 : Notes × Mem W.G × Secrets W.G := (⟨0, fun _ => none⟩, Mem.empty, ⟨(pairKey · p), 0, 0, 0⟩)
  have init : Rel lh a (ideal p) (fun y => o (.inl y)) Table.empty u0.1 u0.2.1 u0.2.2 := h0.1 lh a (ideal p) _
  have c := coupled_run_bad stays hh (ℬ a.1 a.2) Table.empty _ init
  have := c (finL lh a f o) (finR a o) (finL_le_one lh a f o) fun r r' h => by
    rcases h with b | ⟨e, rel⟩
    · rw [finL_bad lh a f o r b]; exact bot_le
    · rw [show r' = (r.1, r'.2) from Prod.ext e.symm rfl]; exact fin_le ok lh a p f o ag r r'.2 rel
  simpa using this

end Flurry.Model.Bridge
