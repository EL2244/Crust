import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundEnd
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryShape
/-! # What a helper hears -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω ω₁ : Table c.p lock} {k k₁ : Notes c} {T : Tab c} {t t' : Trace c} {e : Entry c} {n : ℕ}
  {w : Where c} {B B' : Back c} {τ : Bool} {pk : Rho × Vec 6 Fq} {s s' : Rec c} {b : Bytes}

/-- The node reads a broadcast. -/
def round_wide {κ : ℕ} {S α : Type} (K : Plan κ S α) : Bool := K matches .show .. | .list ..
theorem round_wide_like {κ : ℕ} {S S₁ S₂ α α₁ α₂ : Type} {f : S₁ → S} {f' : S₂ → S} {φ : α₁ → α} {φ' : α₂ → α} {K : Plan κ S₁ α₁} {K' : Plan κ S₂ α₂}
    (h : K.map f φ = K'.map f' φ') : round_wide K = round_wide K' := by
  cases K <;> cases K' <;> first | rfl | cases h
/-- How the view and the digest change. -/
def Grew (y y' : Helper c.g) (wide : Bool) (d b : Bytes) : Prop :=
  (wide = false ∧ y'.dg = y.dg ∧ ∃ l, y'.view = y.view ++ l ∧ (l = [.taken] ∨ l = [.echoed, .taken] ∨ l = [.echoed])) ∨
    (wide = true ∧ y'.dg = d ∧ ∃ i, y'.view = y.view ++ [i] ∧ broadcast i = some b)
theorem round_grew {α : Type} {y y' : Helper c.g} {me} {K : Plan c.k Fq α} {m d} (h : round_hearAt (g := c.g) y me K m { y with dg := d } b = .ok y') :
    Grew y y' (round_wide K) d b := by
  unfold round_hearAt at h
  dsimp only at h
  split at h
  · split at h <;> cases h; exact .inl ⟨rfl, rfl, _, rfl, .inl rfl⟩
  · split at h <;> (try split_ifs at h) <;> cases h; exact .inl ⟨rfl, rfl, _, rfl, .inr (.inl rfl)⟩
  · split at h <;> (try split_ifs at h) <;> cases h; exact .inl ⟨rfl, rfl, _, rfl, .inr (.inr rfl)⟩
  · split at h <;> cases h
    rename_i o hr
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
    have := read_some hx
    exact .inr ⟨rfl, rfl, _, rfl, congrArg some this⟩
  · split at h <;> (try split_ifs at h) <;> cases h
    rename_i v _ _ L hr _ _
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hr
    refine .inr ⟨rfl, rfl, _, rfl, congrArg some (Eq.trans ?_ (read_some hx))⟩
    congr 3; funext a
    congr 1
    refine List.ext_getElem (by simp [polysOf, x.2 a]) fun i h1 h2 => ?_
    have hi : i < v.length := x.2 a ▸ h2
    have := polysOf_eval (Deal.helper_inj (M := c.M) (by have := c.valid.2.2.1.2; omega)) x.1 hi a
    rw [List.getD_eq_getElem _ _ (by simpa [polysOf] using hi), List.getD_eq_getElem _ _ h2] at this
    rw [List.getElem_map]; exact this
  · cases h
/-- The first honest helper whose echo is lacking. -/
def round_lack (k : Notes c) (e : Entry c) : Option (Fin c.M) :=
  (List.finRange c.M).find? fun a => a ≠ e.j ∧ a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes
/-- The MAC that was given for that helper is not the one at its spot. -/
def Unforged (D : Lot c) (k : Notes c) (e : Entry c) (b : Bytes) : Prop := ∀ f v t a, e.blank blank D.zero = .echo f →
  readDelivery (round_due e.y e.j f) b = some (v, t) → round_lack k e = some a →
  ofFn (D.u (.hid e.r (.mac (label "echo", [zeroKey, e.y.rid, le 4 a, le 4 e.j, le 4 (e.y.echoStage (.echo f)), e.y.dg]))) : Fin 32 → Fin 256) ≠ t a
def Listened (D : Lot c) (ω : Table c.p lock) (n : ℕ) (pk : Rho × Vec 6 Fq) (s s' : Rec c) (k : Notes c) (e : Entry c) (b : Bytes) :
    Except (Abort × List (Inp × Bytes)) (Entry c) → Prop
  | .ok e' => ∃ y', e' = { e with y := y' } ∧ y'.rid = e.y.rid ∧ y'.stage = e.y.stage ∧ Up (D.cor e) D.zero ω n pk s' e' ∧ Moved n s s' [] ∧
      Grew e.y y' (round_wide (e.blank blank D.zero)) (ofFn (D.O.digest (label "common") [e.y.dg, b])) b ∧
      (D.Sound → Feeds D ω e → e.y.hear D.O (partOf D.key pk e) b = .ok y')
  | .error a => s' = s ∧ (D.Sound → Feeds D ω e → Unforged D k e b → e.y.hear D.O (partOf D.key pk e) b = .error a.1)
/-- The MACs that `hear` fetches. -/
def round_peers (k : Notes c) (e : Entry c) : List (Fin c.M) :=
  (List.finRange c.M).filter fun a => a ≠ e.j ∧ (a ∈ c.Ch ∨ (a, e.rid, e.y.view) ∈ k.echoes)
def round_in (D : Lot c) (k : Notes c) (e : Entry c) : List (Point × Bool) :=
  if e.blank blank D.zero matches .echo _ then (round_peers k e).map (echoAt D.zero e (e.y.echoStage (e.blank blank D.zero)) false) else []
theorem round_due_like {S α : Type} {f : Fq → S} {φ : (Fin e.t → Circuit.Out c.k Fq) → α} {x x' : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)}
    (h : x.map f φ = x'.map f φ) : round_due (g := c.g) e.y e.j x = round_due (g := c.g) e.y e.j x' := by
  cases x <;> cases x' <;> first | rfl | cases h
/-- At an echo that is read, `Play.hear` passes or names the lacking helpers. -/
theorem round_forged {O key kb g f v tg a} (hb : e.blank O key = .echo f) (hr : readDelivery (round_due e.y e.j f) b = some (v, tg))
    (ha : a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ kb.echoes) {r} (d : Did g ω₁ T (Play.hear O key n e kb b) s r s') : ∃ l, r = .error (.Echo, l) ∧ s' = s := by
  unfold Play.hear at d
  dsimp only at d
  rw [hb] at d
  cases f <;> dsimp only at d <;> erw [hr] at d <;> dsimp only at d <;> rw [if_neg fun q => ha.2 (q.2 a ha.1)] at d <;>
    exact ⟨_, (did_pure.1 d).1.symm, (did_pure.1 d).2.symm⟩
theorem round_unforged {O key kb g a} (d : Did g ω₁ T (Play.hear O key n e kb b) s (.error a) s')
    (no : ∀ f v tg, e.blank O key = .echo f → readDelivery (round_due e.y e.j f) b = some (v, tg) → ∀ a ∉ c.Ch, (a, e.rid, e.y.view) ∈ kb.echoes) :
    a.2 = [] := by
  have nil {x} (d : Did g ω₁ T (pure (.error (x, []))) s (.error a : Except _ (Entry c)) s') : a.2 = [] := by cases (did_pure.1 d).1; rfl
  have good {p : Moves c (Entry c)} {s} (d : Did g ω₁ T (Except.ok <$> p) s (.error a) s') : a.2 = [] := by obtain ⟨_, -, q⟩ := did_map.1 d; cases q
  unfold Play.hear at d
  dsimp only at d
  generalize e.blank O key = K at d no
  cases K with
  | echo f =>
    replace no := fun v tg => no f v tg rfl
    cases f <;> dsimp only at d <;> split at d <;> first
      | exact nil d
      | (rename_i v tg hr
         split_ifs at d
         · obtain ⟨_, _, -, d⟩ := did_bind.1 d; exact good d
         · cases (did_pure.1 d).1
           rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
           exact fun x _ hx => (of_decide_eq_true hx).2 (no v tg hr x (of_decide_eq_true hx).1))
  | take _ => dsimp only at d; split at d; exacts [good d, nil d]
  | «show» _ _ =>
    dsimp only at d; split at d
    · obtain ⟨_, _, -, d⟩ := did_bind.1 d; cases (did_pure.1 d).1
    · exact nil d
  | list _ _ =>
    dsimp only at d; split at d
    · split_ifs at d
      · exact nil d
      · obtain ⟨_, _, -, d⟩ := did_bind.1 d; cases (did_pure.1 d).1
      · exact nil d
    · exact nil d
  | _ => exact nil d
theorem round_in_macs : ∀ z ∈ round_in D k e, ∃ x, z.1 = .mac x := by
  intro z hz
  unfold round_in at hz
  split_ifs at hz
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; exact ⟨_, rfl⟩
  · cases hz
attribute [local irreducible] Helper.node Proc.signAt base Helper.hear in
theorem round_listened [Wide] {O : Oracles} {d : Dig} (hd : round_wide (e.blank blank D.zero) = true → d = D.u (.dig (label "common", [e.y.dg, b])))
    (hO : O = oraclesOf (update (D.fetched e.r (bought D.zero e ++ round_in D k e)) (.dig (label "common", [e.y.dg, b])) d))
    (u : Up (D.cor e) D.zero ω₁ n pk s e) (he : ∀ a rid V, (a, Said.echo rid V) ∈ s.said ↔ (a, rid, V) ∈ k.echoes)
    (ho : ∀ v f, nodeOf (D.cor e) D.zero ω₁ pk e = .list v f → e.own = v.map (·.1))
    (hm : (∃ f, nodeOf (D.cor e) D.zero ω₁ pk e = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ s.said)
    {g r} (did : Did g ω₁ T (Play.hear O D.zero n e k.toBook b) s r s') : Listened D ω₁ n pk s s' k e b r := by
  have hv : O.values = (D.cor e).values := hO ▸ (round_values (D := D) (e := e) round_in_macs _ d).1
  obtain ⟨hj, hc⟩ := counted_of u.reach u.proc
  have u' := round_up hv.symm u
  rw [← round_nodeOf hv] at ho hm
  have sv := serves_base (O := O) (key := D.zero) (ω := ω₁) (n := n) hj
  have sh : (base O D.zero ω₁ n e).short = O.short := by unfold base; exact foldl_short _ _
  have sk := node_skel' (O := O) (key := D.zero) (ω := ω₁) (pk := pk) e
  have lk := sk.trans (blank_skel (O := blank) (key := D.zero) e).symm
  have lk' := sk.trans (blank_skel (O := O) (key := D.zero) e).symm
  have dg (h : round_wide (e.blank blank D.zero) = true) : O.digest (label "common") [e.y.dg, b] = D.O.digest (label "common") [e.y.dg, b] := by
    rw [hO, hd h]; exact update_self (Point.dig (label "common", [e.y.dg, b])) _ _
  have mine {f} (h : nodeOf O D.zero ω₁ pk e = .echo f) : (e.j, e.rid, e.y.view) ∈ k.echoes := (he _ _ _).1 (hm ⟨f, h⟩)
  have real (S : D.Sound) (F : Feeds D ω₁ e) (all : ∀ f v tg, nodeOf O D.zero ω₁ pk e = .echo f →
      readDelivery (round_due e.y e.j f) b = some (v, tg) → ∀ a ∉ c.Ch, (a, e.rid, e.y.view) ∈ k.echoes) :
      e.y.hear D.O (partOf D.key pk e) b = e.y.hear (base O D.zero ω₁ n e) (partOf D.zero pk e) b := by
    have tw := F.twin sv hv (GyreHelped.expand pk.1)
    have nd : e.y.node D.O (partOf D.key pk e) = nodeOf O D.zero ω₁ pk e := tw.node.trans (u'.node sv)
    refine tw.hear (fun f v tg hn hr i hi => ?_) fun h => ?_
    · have hn' := nd.symm.trans hn
      have st := stage_like e.y lk
      rw [hn'] at lk st
      obtain ⟨x, hb, -⟩ := Plan.map_eq_echo lk.symm
      refine round_mac (out := false) S hj (P := round_peers k e) (b := i) (List.mem_filter.2 ⟨List.mem_finRange _,
        decide_eq_true ⟨hi, (Classical.em _).imp_right (all f v tg hn' hr i)⟩⟩) hi _ (sh.trans ?_)
      rw [hO, round_in, st, hb, if_pos rfl]
      funext l p
      exact update_of_ne (a := Point.mac (l, p)) (by simp) _ _
    · rw [absorb_eq sv]
      unfold Helper.absorb
      rw [dg ((round_wide_like lk).symm.trans (by rw [← nd]; rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl))]
  have sp := hear_spec u' he ho hm did
  by_cases lack : ∃ f v tg a, nodeOf O D.zero ω₁ pk e = .echo f ∧ readDelivery (round_due e.y e.j f) b = some (v, tg) ∧
      a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes
  · obtain ⟨f, v, tg, a, hn, hr, ha⟩ := lack
    have st := stage_like e.y lk
    rw [hn] at lk lk' st
    obtain ⟨x, hb, hx⟩ := Plan.map_eq_echo lk.symm
    obtain ⟨x', hb', hx'⟩ := Plan.map_eq_echo lk'.symm
    obtain ⟨l, rfl, rfl⟩ := round_forged hb' (round_due_like hx' ▸ hr) ha did
    refine ⟨rfl, fun S F un => ?_⟩
    obtain ⟨a₀, h₀⟩ : ∃ a₀, round_lack k e = some a₀ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, List.mem_finRange _,
      decide_eq_true ⟨fun q => ha.2 (q ▸ mine hn), ha⟩⟩)
    obtain ⟨p1, p2, -⟩ : a₀ ≠ e.j ∧ a₀ ∉ c.Ch ∧ (a₀, e.rid, e.y.view) ∉ k.echoes := by simpa using List.find?_some h₀
    have tw := F.twin sv hv (GyreHelped.expand pk.1)
    rw [round_hear_eq, tw.node.trans (u'.node sv), hn]
    refine round_hearAt_forged hr p1 fun q => un x v tg a₀ hb (round_due_like hx ▸ hr) h₀ (Eq.trans ?_ q.symm)
    rw [st, hb]
    have mm : e.y.mac D.O (partOf D.key pk e) a₀ e.j (e.y.echoStage x.echo) = e.y.mac (oraclesOf (D.fetched e.r (bought D.zero e ++
        [a₀].map (echoAt D.zero e (e.y.echoStage x.echo) false)))) (e.part D.zero (GyreHelped.expand pk.1)) a₀ e.j (e.y.echoStage x.echo) :=
      round_mac (out := false) S hj (P := [a₀]) (b := a₀) List.mem_cons_self p1 _ rfl
    refine Eq.trans ?_ mm.symm
    unfold Helper.mac
    rw [if_neg (show ¬ a₀ = (e.part D.zero (GyreHelped.expand pk.1)).me from p1)]
    have z : (e.part D.zero (GyreHelped.expand pk.1)).key a₀ = zeroKey := congrArg ofFn (if_neg (not_or.2 ⟨hj, p2⟩))
    rw [z]
    refine congrArg ofFn (fetched_hit (own := true) (z := .mac _) (List.mem_append_right _ (List.mem_singleton.2 ?_)) fun o m => ?_).symm
    · simp only [echoAt, p2, ← z]; rfl
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨-, _, m⟩ := round_bought m; cases m
      · simpa [echoAt, p2] using congrArg Prod.snd (List.mem_singleton.1 m)
  · have all (f v tg) (hn : nodeOf O D.zero ω₁ pk e = .echo f) (hr : readDelivery (round_due e.y e.j f) b = some (v, tg)) (a) (ha : a ∉ c.Ch) :
        (a, e.rid, e.y.view) ∈ k.echoes := by_contra fun q => lack ⟨f, v, tg, a, hn, hr, ha, q⟩
    rcases r with a | e'
    · have nil := round_unforged did fun f v tg hb hr => by
        rw [hb] at lk'
        obtain ⟨x, hn, hx⟩ := Plan.map_eq_echo lk'
        exact all x v tg hn (round_due_like hx ▸ hr)
      exact ⟨sp.1, fun S F _ => (real S F all).trans (sp.2.2 _ sv ⟨by simp [nil], fun _ => sh⟩)⟩
    · obtain ⟨y', rfl, f1, f2, f3, f4, f5⟩ := sp
      have g1 := f5 _ sv sh
      refine ⟨y', rfl, f1, f2, round_up hv f3, f4, ?_, fun S F => (real S F all).trans g1⟩
      rw [round_hear_eq, u'.node sv, absorb_eq sv] at g1
      have := round_grew g1
      rw [round_wide_like lk] at this
      rcases this with h | h
      · exact .inl h
      · exact .inr ⟨h.1, dg h.1 ▸ h.2.1, h.2.2⟩
theorem round_hear [Wide] (sol : Solid ω B) {r} (h : Go D.u τ (serveT (serve ω w) (hear D.zero n e k b) B) t ((r, k₁), B') t') :
    B'.T = B.T ∧ B'.C = B.C ∧ Grows t t' ∧ Solid ω B' ∧ (k₁ = if round_wide (e.blank blank D.zero) then
      { k with seen := ((label "common", [e.y.dg, b]), D.u (.dig (label "common", [e.y.dg, b]))) :: k.seen } else k) ∧
    ∀ C' pk, B.C.Le C' → Up (D.cor e) D.zero (tableOf ω C') n pk B.s e → (∀ a rid V, (a, Said.echo rid V) ∈ B.s.said ↔ (a, rid, V) ∈ k.echoes) →
      (∀ v f, nodeOf (D.cor e) D.zero (tableOf ω C') pk e = .list v f → e.own = v.map (·.1)) →
      ((∃ f, nodeOf (D.cor e) D.zero (tableOf ω C') pk e = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ B.s.said) →
      Listened D (tableOf ω C') n pk B.s B'.s k e b r := by
  rw [show hear D.zero n e k b = (if round_wide (e.blank blank D.zero) then hashed k (label "common", [e.y.dg, b]) else pure (0, k)) >>= fun x =>
      fetch e.r (bought D.zero e ++ round_in D k e) >>= fun F => (·, x.2) <$>
        moves (Play.hear (oraclesOf (update F (.dig (label "common", [e.y.dg, b])) x.1)) D.zero n e k.toBook b) by
    unfold hear round_in
    dsimp only
    generalize e.blank blank D.zero = K
    cases K <;> rfl] at h
  obtain ⟨x, B₀, t₀, h0, h⟩ := serves_bind.1 h
  obtain ⟨F, B₁, t₁, h1, h⟩ := serves_bind.1 h
  obtain ⟨r', h2, q⟩ := serves_map.1 h
  cases q
  obtain ⟨rfl, rfl, gr⟩ := go_fetch h1
  have first : B₁ = B ∧ Grows t t₀ ∧ (round_wide (e.blank blank D.zero) = true → x.1 = D.u (.dig (label "common", [e.y.dg, b]))) ∧
      x.2 = if round_wide (e.blank blank D.zero) then
        { k with seen := ((label "common", [e.y.dg, b]), D.u (.dig (label "common", [e.y.dg, b]))) :: k.seen } else k := by
    split_ifs at h0 ⊢ with wide
    · obtain ⟨rfl, rfl, rfl⟩ := go_hashed h0; exact ⟨rfl, grows_used _, fun _ => rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 h0; exact ⟨rfl, .refl _, fun q => absurd q wide, rfl⟩
  obtain ⟨rfl, g0, hd, hk⟩ := first
  rw [go_moves] at h2
  obtain ⟨e1, e2, rfl⟩ := round_silent (round_hear_calls _ _ _ _) h2
  obtain ⟨sol', -, -, did⟩ := did_moves (round_third (round_hear_calls _ _ _ _)) sol h2
  exact ⟨e1, e2, g0.trans gr, sol', hk, fun C' pk le u he ho hm => round_listened hd rfl u he ho hm (did 0 B'.T C' (.refl _) (e2 ▸ le))⟩
end Refine.GyreHelpedBatch.Play.Hashed
