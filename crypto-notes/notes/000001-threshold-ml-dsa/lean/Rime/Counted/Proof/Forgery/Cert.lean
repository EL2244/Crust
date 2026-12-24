import Rime.Counted.Proof.Forgery.Serve
open Cost Rime.Counted.Library.Programs Rime.Counted.Outer Rime.Counted.Protocol Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans forger)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {κ : Dues} {δ : ℝ≥0∞} {v w t : Val} {j : ℕ} {α : Type} (use : Bool) (i : HonestParty x.G)

abbrev layer := split (forger x.C x.S use i) (Piece.law x.L) (eufWay x)
def held (φ : Fees) (j : ℕ) : Cost.Rep (layer use i).σ := fun s w => ∃ vk : Keys x.ρ x.W, Plainly ⟨1, vk⟩ ∧ w.fst = pair (Cost.Data.code s.1) (Cost.Data.code vk) ∧
  links j s.2.1 w.snd.fst ∧ st ⟨1, vk⟩ (textFees (lowFees φ)) (2 * j) s.2.2.2.2 w.snd.snd
variable {use i}
theorem held.mono {s} (h : held use i φ j s w) : held use i φ (j + 1) s w :=
  let ⟨vk, a, b, c, d⟩ := h; ⟨vk, a, b, links_of c, d.mono (by omega)⟩
theorem via_low [h : Lends E x φ] [Tolled E φ] {vk} : Via E δ (below E x φ) v (low x) (widePort ⟨1, vk⟩ (lowFees φ)) (.num 0) (wideCode x) 1 :=
  ⟨_, _, rfl, le_rfl, wide_vias⟩

def hash (z : Hash) : Lo x (Ans x.L z) := .ask (.inl (.inl z)) .ret
theorem asked_eq (p : Shake.Code x.C.L α) : (Shake.asked x.C p).via (through (eufWay x)) = p.via hash := Cost.via_via _ _ _
instance : Handles E δ (below E x φ) v x hash tagged (x.lam + (hashFee φ x.lam + 70) + 6) :=
  Handles.tagged (J := below E x φ) (e := fun z => Sum.inl (Sum.inl z)) (k := fun _ r => r) fun z hz => ⟨⟨rfl, by
    change 1 + (Cost.Data.code z).size + 1 ≤ _; unfold most; omega, nofun⟩, by
    have := Nat.mul_le_mul_left φ.bit hz
    change hashFee φ (Cost.Data.code z).size + 64 + 6 ≤ _
    unfold hashFee; omega, fun _ _ => id⟩
abbrev boxed' (x : Caps) (φ : Fees) : ℕ := x.b * (x.lam + 83) + x.b * hashFee φ x.lam
def signer' (y : Signed × Key) : Lo x (Option Bytes) := .ask (.inl (.inr y)) .ret
def keysOf (k : Fin x.ρ.n → B 2592) : Keys x.ρ x.W := fun j => if Honest (G := x.G) j then some (k j) else none
theorem first_eq (vk : B 2592) : (layer use i).first vk = sample (unif (Fin x.ρ.n → Key)) >>= fun xi =>
    (each x.ρ.n fun j => if j = i.1 ∨ ¬ Honest (G := x.G) j then pure vk else (x.S.key (xi j)).via hash) >>= fun k =>
      pure (keysOf k, xi, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin fun j => k j.1).2) := by
  refine (split_first (L := forger x.C x.S use i) _).trans ?_
  change Prog.draw _ (fun xi => Prog.via _ (Prog.bind (Shake.asked _ _) _)) = Prog.draw _ fun xi => Prog.bind (each _ _) _
  refine congrArg _ (funext fun xi => (Cost.via_bind _ _ _).trans (congrArg₂ Prog.bind ?_ rfl))
  refine (asked_eq _).trans ((via_each _ _).trans (congrArg _ (funext fun j => ?_)))
  simp only [Honest, not_not]
  split_ifs <;> rfl
theorem first_made (i : HonestParty x.G) : Made 1200 fun c => ∀ E φ [Lends E x φ], ∀ δ κ [Scheme E x κ] use (vk : B 2592), Cost.Ex E δ (below E x φ) (Cost.Data.code vk)
    ((layer use i).first vk) (Cost.both exact (held use i φ 0)) c (5 * κ.key + 5 * boxed' x φ + 14000) := by
  apply Exists.intro; refine ⟨fun E φ L δ κ _ use vk => ?_, ?_⟩
  · have : Has (sized 20738) vk (Cost.Data.code vk) := ⟨rfl, (Witness.b_size vk).le⟩
    have {v} : Ev E v i.1 (sized 4) (Protocol.fixed i.1 4) 4 := ev_fixed (party_size L.row _) ⟨rfl, party_size L.row _⟩
    rw [first_eq]
    refine' Ex.mono (Outer.ex_bind (E := E) (v := Cost.Data.code vk) (r := table (sized 258)) inferInstance fun xi xw hx => ?a) (fun _ _ => id) ?b
    case a =>
      have : Has _ xi xw := ⟨hx⟩
      refine' Outer.ex_bind (r := table (sized 20738)) (Ex.mono inferInstance (fun _ _ g => Sub.out _ _ g) le_rfl) fun k kw hk => ?c
      case c =>
        have : Has _ k kw := ⟨hk⟩
        have a : Ev E (pair (pair (Cost.Data.code vk) xw) kw) (keysOf k) exact _ _ := ev_stored (Ev.want (e := fun j =>
          Outer.whole (if Honest (G := x.G) j then some (k j) else none)) (r := table (sized (max (20738 + 3) 1))))
        have b : Ev E (pair (pair (Cost.Data.code vk) xw) kw) xi exact _ _ := ev_stored (b := 258) Ev.want
        refine Ex.pure (h := (b.two a).comp (c' := .pair .snd (.pair .id (.num 0))) (m' := 5) fun _ ⟨_, _, e, p, q⟩ => ?_)
        subst e p q
        refine Ev.by rfl ⟨rfl, keysOf k, ⟨rfl, fun j h => by simp [keysOf, h]⟩, rfl, ⟨⟨rfl, le_rfl⟩, fun _ => get_zero _, fun _ => get_zero _,
          fun _ => get_zero _⟩, ⟨rfl, rfl, rfl, nofun⟩, rfl, rfl, ⟨⟨rfl, le_rfl⟩, fun _ => get_zero _, rfl, le_rfl⟩, ⟨⟨rfl, le_rfl⟩, fun _ => get_zero _⟩,
          fun _ => (get_zero _).symm ▸ Blank.out (r := linked) (x := x.T.empty), Blank.out (r := logAt _) (x := []), asSet_zero (by simp [parts, Shell.begin]), rfl⟩
    case b => simp only [wd_eq, size_small, Nat.mul_add, show Nat.size 32 = 6 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem want_made (i : HonestParty x.G) : Made 300 fun c => ∀ E φ [Lends E x φ], ∀ δ κ [Scheme E x κ] use j (y : Shake.Want x.ρ.n) s t,
    y.2.1.1.length + y.2.1.2.length ≤ 128 → held use i φ j s t → Cost.Ex E δ (below E x φ) (pair (Cost.Data.code (2, y)) t) ((layer use i).host (.inr y) s)
      (Cost.both (sized (α := Option Bytes) (2 ^ 23 + 3)) (held use i φ (j + 1))) c (φ.req + κ.sign + boxed' x φ + 3500) := by
  apply Exists.intro; refine ⟨fun E φ L δ κ _ use j ⟨m, ⟨a, y⟩, rnd⟩ s t hl hs => ?_, ?_⟩
  · have e : (layer use i).host (.inr (m, (a, y), rnd)) s = (·, s) <$> if m = i.1 then signer' ((a, y), rnd) else
        if ¬ Honest (G := x.G) m then pure (Outer.whole none) else (x.S.sign (s.1 m) a y rnd).via hash := by
      refine (split_host (L := forger x.C x.S use i) _ _).trans ?_
      change Prog.via _ (ite _ _ (ite _ _ _)) = _
      simp only [Honest, not_not]
      by_cases g : m = i.1
      · simp only [g, if_true]; rfl
      · by_cases g' : m ∈ x.W₀.C
        · simp only [g, g', if_true, if_false]; rfl
        · simp only [g, g', if_false]; exact (via_map _ _ _).trans (congrArg _ (asked_eq _))
    rw [e]
    have := Fact.mk hl
    have {v} : Ev E v i.1 (sized 4) (Protocol.fixed i.1 4) 4 := ev_fixed (party_size L.row _) ⟨rfl, party_size L.row _⟩
    have up := hs.mono
    obtain ⟨vk, -, ht, -⟩ := hs
    let v := pair (Cost.Data.code (2, m, (a, y), rnd)) t
    have := Var.by (v := v) (c := .comp .fst (.comp .fst .snd)) (r := sized _) (a := s.1) (n := 5) (w := Cost.Data.code s.1)
      (fun _ => congrArg (fun u => Prog.ret (Val.fst u, 5)) ht) ⟨rfl, Outer.parties_size s.1⟩
    have := var_code (v := v) (y := m) arg₁ (party_size L.row m) fun _ => rfl
    have := var_code (v := v) (y := a) (.comp .fst arg₂) le_rfl fun _ => rfl
    have := var_code (v := v) (y := y) (.comp .snd arg₂) le_rfl fun _ => rfl
    have := var_code (v := v) (y := rnd) rest₃ le_rfl fun _ => rfl
    have s' : (Cost.Data.code ((a, y), rnd)).size ≤ 1290 := by simp only [size_pair, Cost.Met.bytes_size, key_size]; dsimp only at hl; omega
    have : Cost.Ex E δ (below E x φ) v (signer' ((a, y), rnd)) (sized (α := Option Bytes) (2 ^ 23)) _ _ :=
      ex_ask (J := below E x φ) (z := .inl (.inr ((a, y), rnd))) (c := .pair (.num 1) rest₂) (n := 8) (b := 1293) (Ev.by rfl ⟨⟨rfl,
        (size_tag le_rfl s').trans (by unfold most; omega), fun _ e => by cases e; exact hl⟩, size_tag le_rfl s'⟩)
    refine Ex.mono (ex_map inferInstance fun r u hr => ev_keep (ev_id hr) up) (fun _ _ g => ⟨sized_le (by norm_num) g.1, g.2⟩) ?_
    simp only [boxed', Nat.mul_add, Chain.onto, signsPort]; omega
  · exact Sized.out.trans (by decide +kernel)

abbrev namedC (x : Caps) : Code := .pair (.num 1) (.pair (.num 0) (.pair body' (.pair
  (.comp (keyed_made x).code (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd body'))) (.num 0))))
abbrev prepC (x : Caps) : Code := .pair (.pair (.ite arg₁ .fst (namedC x)) (.comp .fst (.comp .snd .snd))) (.comp .snd (.comp .snd .snd))
theorem prep_ev [Fact (x.ρ ∈ Rime.rows)] {y : Move x.ρ x.W} {vk u} (hb : (Cost.Data.code y).size ≤ φ.β) (ht : t.fst = pair u (Cost.Data.code vk)) :
    Ev E (pair (pair (num 1) (Cost.Data.code y)) t) () (fun _ w => ∃ v, w = pair (pair (pair (num 1) v) t.snd.fst) t.snd.snd ∧ moveCall ⟨1, vk⟩ φ y v) (prepC x) 630100 := by
  have k : Ev E (pair (pair (num 1) (Cost.Data.code y)) t) () (fun _ w => ∃ v, w = pair (num 1) v ∧ moveCall ⟨1, vk⟩ φ y v) (.ite arg₁ .fst (namedC x)) 630060 := by
    cases y with
    | name p =>
      obtain ⟨_, m, h1, ⟨rfl, -⟩, h2⟩ := ((keyed_made x).spec E vk p.keys).out
      refine ⟨pair (num 1) (tuple [num 0, Cost.Data.code p, Cost.Data.code (Keyed ⟨1, vk⟩ p)]), 5 + (2 + (1 + (5 + (5 + 7 + 1 + m + 1 + 1 + 1) + 1) + 1) + 1) + 1, ?_,
        ⟨_, rfl, _, rfl, rfl, (le_pair hb).2⟩, by omega⟩
      refine run_else rfl ?_
      change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E _ (pair t.fst.snd (Cost.Data.code p.keys))) _) _) _) _) _ = _
      rw [ht]; change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E _ (pair (Cost.Data.code vk) (Cost.Data.code p.keys))) _) _) _) _) _ = _
      rw [h1]; rfl
    | _ => exact ⟨_, 5 + 1 + 1, run_then rfl nofun rfl, ⟨_, rfl, rfl, hb⟩, by omega⟩
  exact (((k.two (Ev.by (a := ()) (r := fun _ w => w = t.snd.fst) (n := 5) rfl rfl)).two (Ev.by (a := ()) (r := fun _ w => w = t.snd.snd) (n := 5) rfl rfl)).as
    fun _ ⟨_, _, e, ⟨_, _, e', ⟨v, a, b⟩, c⟩, d⟩ => ⟨v, by rw [e, e', a, c, d], b⟩).le (by omega)
def moveCode (x : Caps) : Code := .comp (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst))
  (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)))) (.pair .id (.comp (viaCode (.serve sendReduction.host (servingCode x)) (.num 0) (wideCode x)) (prepC x)))
theorem move_ex [L : Lends E x φ] [Tolled E φ] {y : Move x.ρ x.W} {s} (hj : j < 2 ^ 290) (hb : (Cost.Data.code y).size ≤ φ.β) (hs : held use i φ j s t) :
    Cost.Ex E δ (below E x φ) (pair (pair (num 1) (Cost.Data.code y)) t) ((layer use i).host (.inl (.inr y)) s) (Cost.both (moveReply y) (held use i φ (j + 1)))
           (moveCode x) (moveSteps x (lowFees φ) + 630200) := by
  obtain ⟨vk, P, ht, hl, hs⟩ := hs
  rw [move_eq, inner_mid, show Prog.serve (fun c s => (innerMid c s).via (low x)) ((send x).host (.inr y) s.2.1) s.2.2 = _ from (Library.Programs.via_serve _ _ _ _).symm]
  refine Ex.mono (ex_map (n' := 21) (Ex.from (prep_ev (φ := lowFees φ) hb ht) fun _ ⟨v, e, hy⟩ => e ▸ Ex.via (H := via_low (h := L))
    (h := move_mid (L := lends_text (h := lends_low (h := L))) P hj hy hl hs)) fun a w ⟨⟨g, g'⟩, g''⟩ => Ev.by rfl ⟨g, vk, P, ht, g', g''⟩)
    (fun _ _ => id) (by omega)

def handed (i : HonestParty x.G) (o : Option (Shell.Forged x.G)) : Option (Signed × Bytes) :=
  o.bind fun y => if y.1.1 = i.1 then y.2.2.2.map fun a => Outer.whole (y.2.1, a) else none
def ending (use : Bool) (i : HonestParty x.G) (r : RecoveryData x.G) (s : Kept x) : Mid x (Option (Signed × Bytes)) := handed i <$> s.2.2.forged.elim
  (spot s.2 <$> (s.2.1.description.elim (pure []) (seals · (if use then s.1.getD r else r))).run.via base) fun y => pure (some y)
theorem last_eq (f : Output x.ρ x.W) (s : (layer use i).σ) : (layer use i).last f s = (ending use i f.recoveryData s.2.2.2.2).via (low x) := by
  refine (split_last (L := forger x.C x.S use i) _ _).trans ((via_map _ _ _).trans (Eq.trans (congrArg₂ _ ?_ ((Cost.via_via _ _ _).trans ?_)) (via_map _ _ _).symm))
  · exact funext fun o => congrArg o.bind (funext fun y => by simp only [Subtype.ext_iff]; rfl)
  · cases use <;> exact (way_full _ _).trans ((via_full _).trans (congrArg _ (low_signs _)))
theorem last_made (use : Bool) (i : HonestParty x.G) : Made 2000 fun c => ∀ E φ [Lends E x φ], ∀ ψ δ θ j (r : RecoveryData x.G) (s : Kept x) u t, φ = textFees ψ →
    Plainly θ → sized φ.β r u → st θ φ j s t → Cost.Ex E δ (widePort θ ψ) (pair u t) (ending use i r s) (sized (2 * φ.β)) c (certPrice.at φ + 5 * φ.β + 11300) := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ j r s u t e P hr hs => ?_, ?_⟩
  · subst e
    have {v} : Ev E v i.1 (sized 4) (Protocol.fixed i.1 4) 4 := ev_fixed (party_size L.row _) ⟨rfl, party_size L.row _⟩
    have {v} : Ev E v (use = true) (sized 2) (Protocol.fixed (use = true) 2) 2 := ev_fixed (Small.out _) ⟨rfl, Small.out _⟩
    have : Has _ (parts s) t := ⟨hs.2⟩
    have := Var.by (v := pair u t) (c := .fst) (fun _ => rfl) hr
    have k : Ev E (pair u t) (parts s).2.1 (maybe (named θ (textFees ψ))) _ _ := Ev.want
    have k' : Ev E (pair u t) (if use = true then (parts s).1.getD r else r) (sized (textFees ψ).β) _ _ := Ev.want
    refine' Ex.mono (ex_map (E := E) (v := pair u t) (r := maybe (forged (textFees ψ).β)) (ex_elim (o := (parts s).2.2.2.2.2.2.2) (r := forged (textFees ψ).β) Ev.want (ex_map (Ex.from
      (k.two k') fun _ ⟨a, b, e, g, g'⟩ => e ▸ (certs_made x).spec E _ ψ δ θ _ _ a b rfl g g') fun l w hl => spot_made.spec x E θ _ j _ s l u t w P hs hl)
      fun y w hy _ => Ex.pure (h := (ev_snd hy).tag 1 (y := some y) (r' := maybe (forged _)) fun _ g => ⟨rfl, g⟩)) fun o w ho => ?b) (fun _ _ => id) ?c
    case b =>
      have : Has (maybe (offered (textFees ψ).β)) o w := ⟨Outer.maybe_mono (fun _ _ g => g.1) ho⟩
      refine (inferInstance : Ev E (pair (pair u t) w) (o.bind fun y => if y.1.1 = i.1 then y.2.2.2.map fun a => Outer.whole (y.2.1, a) else none)
        _ _ _).as fun w' g => ?_
      obtain ⟨rfl, -⟩ := sized_maybe g
      refine ⟨rfl, ?_⟩
      have := (size_pos u).trans hr.2
      rcases o with _ | ⟨m, y, z, _ | a⟩ <;> simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some, ite_self]
      · change 1 ≤ _; omega
      · change 1 ≤ _; omega
      · split_ifs
        · obtain rfl : z.1 = y := ho.2.2
          have := ho.2.1.2.2.1 ▸ ho.2.1.2.2.2
          change (Cost.Data.code z.1).size + _ + 1 + (2 + (Cost.Data.code a).size + 1) + 1 ≤ _ at this
          change 2 + ((Cost.Data.code z.1).size + (Cost.Data.code a).size + 1) + 1 ≤ _; omega
        · change 1 ≤ _; omega
    case c => simp only [size_small]; omega
  · exact Sized.out.trans (by decide +kernel)

def lifted (p : Price) : Price := thru (thru p { a := 2 ^ 10, call := 1 } { a := 2 ^ 10, big := 1 } { cell := 1 } { a := 1, bit := 1 } { β := 1, long := 1 }
  { cell := 40 } { req := 1 }) { a := lightWork + 2 ^ 23 + 2 ^ 17, call := 1, bit := 2 ^ 15 + 3 } { a := heavyWork + 2 ^ 25, call := 30, bit := 2 ^ 22 + 90 }
  { a := cellWork + 2 ^ 15, cell := 2, bit := 2 ^ 10 } { a := bitWork + 2, bit := 1 } { β := bitWork + 2, long := 1 } { op := 1 } { req := 1 }
theorem lifted_at (p : Price) (φ : Fees) : (lifted p).at φ = p.at (textFees (lowFees φ)) := by
  rw [lifted, thru_at, thru_at]; congr 1; simp only [textFees, lowFees, Price.at, Fees.mk.injEq, true_and]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
def eufRates (x : Caps) : Rates where
  op := { a := x.b * (x.lam + 83) + 3600, req := 1 }
  req := plus (lifted (plus (dearest x) { call := 1, bit := 395 })) { a := 4900000, β := 28 }
  call := { a := 80, call := 1 }
  bit₀ := 1
  bit₁ := 1
def eufEnd (x : Caps) : Price := upper { a := 5 * (x.b * (x.lam + 83)) + 14000 } (plus (lifted certPrice) { a := 11400, β := 5 })
def eufReduction (use : Bool) (i : HonestParty x.G) : Reduction where
  first := (first_made i).code
  ans := .comp .ask .fst
  host := pick tagC [.id, moveCode x, (want_made i).code] 0
  last := .comp (viaCode (last_made use i).code (.num 0) (wideCode x)) (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .snd)))
theorem euf_cert (x : Caps) : EufCert x (2 ^ 23 + 2 ^ 20) (eufRates x) (eufEnd x) { sign := 1, calls := 1 } { key := 5, calls := 5 } := fun use i => by
  refine ⟨eufReduction use i, ?_, fun E φ L δ _ N u hN κ _ t₁ t₂ => ⟨fun j _ => held use i φ j, fun vk w hw => ?_, ?_, ?_, ?_⟩⟩
  · have a := Sized.out (c := sendReduction.host) (self := by unfold sendReduction sendMoves; infer_instance)
    have a : sendReduction.host.size ≤ 3000 := a.trans (by simp only [wd_eq]; decide +kernel)
    have : Sized sendReduction.host 3000 := ⟨a⟩
    have b := Sized.out (c := (eufReduction use i).host) (self := by unfold eufReduction moveCode; infer_instance)
    have c := Sized.out (c := (eufReduction use i).last) (self := by unfold eufReduction; infer_instance)
    have d : (eufReduction use i).first.size ≤ 1200 := Sized.out (c := (first_made i).code)
    have e : (eufReduction use i).ans.size = 3 := rfl
    simp only [Reduction.size, size_small, Nat.reduceAdd] at *; omega
  · obtain rfl : w = Cost.Data.code vk := hw
    refine ((first_made i).spec E φ δ κ use vk).out.mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
    refine h2.trans (le_trans ?_ (Nat.add_le_add_right (upper_at _ _ φ).1 _))
    simp only [Price.at, Uses.at, boxed']; omega
  · rintro j - ((z | y) | y) v s t k h ⟨_, e, hc, -⟩ - <;> cases h
    obtain rfl := Sum.inl.inj e
    obtain ⟨p, q, rfl⟩ : ∃ p q, v = pair p q := by
      cases v
      exacts [absurd hc.2.1 (by cases z <;> nofun), ⟨_, _, rfl⟩]
    obtain ⟨rfl, rfl, hs⟩ : p = num 0 ∧ q = Cost.Data.code z ∧ q.size ≤ most x φ := hc
    refine .ask (x := Sum.inl (Sum.inl z)) ⟨rfl, by change 1 + (Cost.Data.code z).size + 1 ≤ _; omega, nofun⟩ fun r w hr => .ret ⟨by cases z <;> exact hr, rfl, ?_⟩
    change _ + (0 + (hashFee φ (Cost.Data.code z).size + 64 + 6)) ≤ hashFee _ (Cost.Data.code z).size
    simp only [hashFee, signing, eufRates, Rates.at, Price.at, Val.size, Val.fst, size_small]; ring_nf; omega
  · have : Tolled E φ := ⟨t₁, t₂⟩
    rintro j hj ((z | y) | y) v s t k h ⟨_, e, hc, -⟩ hs <;> obtain rfl := Sum.inl.inj e
    · exact absurd rfl h
    · obtain ⟨p, q, rfl⟩ : ∃ p q, v = pair p q := by
        cases v
        exacts [(nomatch hc.1), ⟨_, _, rfl⟩]
      obtain ⟨rfl, rfl, hb⟩ : p = num 1 ∧ q = Cost.Data.code y ∧ q.size ≤ φ.β := hc
      refine (Ex.pick (k := 1) (m := 3) rfl rfl (move_ex (δ := δ) (hj.trans hN) hb hs)).out.mono fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
      change _ ≤ (eufRates x).req.at φ + k
      simp only [eufRates, plus_at, lifted_at]
      change _ ≤ _ + _ + _ + 28 * φ.β + _ + _ + _ + _ at h2
      generalize (dearest x).at _ = D at *
      simp only [Price.at, size_small] at *; omega
    · obtain ⟨rfl, hl⟩ := hc
      refine (Ex.pick (k := 2) (m := 3) rfl rfl ((want_made i).spec E φ δ κ use j y s t hl hs)).out.mono fun a z g ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, ?_⟩
      change _ ≤ (eufRates x).op.at φ + Uses.at x _ κ φ + k
      simp only [eufRates, Price.at, Uses.at, size_small, boxed'] at *; omega
  · have : Tolled E φ := ⟨t₁, t₂⟩
    rintro j - f _ s t k ⟨rfl, hb⟩ ⟨vk, P, -, -, hs⟩
    rw [last_eq]
    have k := (last_made use i).spec
    refine ((Ex.via (H := via_low (h := L)) (h := @k E _ (lends_text (h := lends_low (h := L))) _ δ _ _ f.recoveryData _ (Cost.Data.code f.recoveryData) _ rfl P
      ⟨rfl, (le_pair hb).1⟩ hs)).after (k := 9) rfl).out.mono fun a z g ⟨h1, h2⟩ => ⟨h1, ?_⟩
    have := (upper_at { a := 5 * (x.b * (x.lam + 83)) + 14000 } (plus (lifted certPrice) { a := 11400, β := 5 }) φ).2
    rw [plus_at, lifted_at, ← eufEnd] at this
    change _ ≤ _ + 5 * φ.β + _ + _ + _ + _ + _ at h2
    simp only [show Price.at { a := 11400, β := 5 } φ = 11400 + 5 * φ.β by simp [Price.at]] at this; omega
end Rime.Counted.Forgery
