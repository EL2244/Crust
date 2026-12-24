import Sylvanite.Spec.Leak.Simulator
import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsVal
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Protocol
/-!
With leakage dropped, the leaking provers match the plain provers, and given `Proofs.Shows.Ok` the leaking parties
match `attempts`, blinding after equally many tries.
-/
namespace Sylvanite
open Sylvanite.Comp hiding pure bind

theorem Comp.map_bind_of {Q R} {α α' β β' : Type} {f : α → α'} {g : β → β'} {a : Comp Q R α} {b}
    {k : α → Comp Q R β} {k' : α' → Comp Q R β'} (h : f <$> a = b) (hk : ∀ o, g <$> k o = k' (f o)) :
    g <$> (a >>= k) = b >>= k' := by
  subst h; simp only [_root_.map_bind, bind_map_left, hk]

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
  (P : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words)
  (tried : X → Words) (O : Oracle m St Msg Leaf Digest X)

theorem map_snd_roundsL (st w c) (r h ms xs) :
    Prod.snd <$> P.roundsL shown O st w c r h ms xs = P.rounds O st w c r h ms xs := by
  induction r generalizing h ms xs with
  | zero => simp [roundsL, rounds]
  | succ r ih =>
    simp only [roundsL, rounds, _root_.map_bind]
    congr 1; funext x
    split_ifs
    · simp only [_root_.map_bind, map_pure, ← ih]
      congr 1; funext h'
      rw [bind_pure_comp]
    · simp

theorem map_snd_findNonceL (h : Digest) (r s : ℕ) :
    Prod.snd <$> P.findNonceL O h r s = P.findNonce O h r s := by
  induction r generalizing s with
  | zero => simp only [findNonceL, findNonce, map_pure]
  | succ r ih =>
    simp only [findNonceL, findNonce, _root_.map_bind, ← ih]
    congr 1; funext x
    split_ifs
    · simp only [map_pure]
    · simp only [bind_pure_comp, Functor.map_map]

theorem map_snd_proveL (st w c) :
    Prod.snd <$> P.proveL shown tried O st w c = P.prove O st w c := by
  simp only [proveL, prove, _root_.map_bind, ← P.map_snd_roundsL shown O, bind_map_left]
  congr 1; funext h₀; congr 1; funext ds; congr 1; funext t; congr 1; funext h₁; congr 1; funext o
  rcases o.2 with _ | ⟨h, ms, xs⟩
  · simp only [map_pure]
  · simp only [_root_.map_bind, ← P.map_snd_findNonceL O, bind_map_left]
    congr 1; funext y
    rcases y.2 with _ | ⟨s, x⟩
    · simp only [map_pure]
    · dsimp only; cases P.pos x <;> simp only [map_pure, Option.map_none, Option.map_some]

end Nizk.Iop

/-- The provers with leakage return what the provers return. -/
structure Proofs.Shows.Ok {P : Params} {H : Hashes P} {N : Proofs P H} (L : N.Shows) : Prop where
  cl : ∀ st K w y r, Prod.snd <$> L.proveCl st K w y r = N.proveCl st K w y r
  pk : ∀ st A w y r, Prod.snd <$> L.provePk st A w y r = N.provePk st A w y r

theorem shows_ok {P : Params} (H : Hashes P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] (c : Nizk.ClientCfg P K) (k : Nizk.KeyCfg P) : (shows H c k).Ok :=
  ⟨fun _ _ _ _ _ => Nizk.Iop.map_snd_proveL .., fun _ _ _ _ _ => Nizk.Iop.map_snd_proveL ..⟩

namespace Leak
open Suite Seeding Final
open Function (partialInv)

section first
variable {Q : Type} {R : Q → Type} {T α : Type} (c : T → Comp Q R (Words × Option α))

theorem count_firstL (ts : List T) :
    Prod.map Prod.fst id <$> firstL c ts = firstSomeN (fun t => Prod.snd <$> c t) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [firstL, firstSomeN, _root_.map_bind, bind_map_left, ← ih]
    congr 1; funext ⟨l, o⟩
    cases o
    · simp only [Functor.map_map]; rfl
    · rfl

theorem snd_firstL (ts : List T) :
    Prod.snd <$> firstL c ts = firstSome (fun t => Prod.snd <$> c t) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [firstL, firstSome, _root_.map_bind, bind_map_left, ← ih]
    congr 1; funext ⟨l, o⟩
    cases o
    · simp only [Functor.map_map]
    · rfl

end first

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} (hL : L.Ok)
  (W : (C.suite N).Codec)

include hL in
theorem snd_keyAttempt (t) : Prod.snd <$> keyAttempt L t = (C.seeding N).keyAttempt t := by
  classical
  unfold keyAttempt Seeding.keyAttempt
  simp only [_root_.map_bind]
  congr 1; funext raw
  erw [show (C.suite N).H.toA raw = C.toA raw from rfl,
    show (C.seeding N).keyCoins t = C.keyCoins t.2 from rfl]
  cases C.toA raw with
  | none => rfl
  | some A =>
    dsimp only
    by_cases h2 : (C.keyCoins t.2).K2
    · rw [if_neg (not_not.2 h2)]
      by_cases h1 : N.cert (C.keyCoins t.2).wit
      · erw [if_neg (not_not.2 ⟨h1, h2⟩)]
        cases (C.seeding N).keyProver t with
        | none => rfl
        | some r =>
          dsimp only
          rw [if_neg (not_not.2 h1)]
          refine map_bind_of (f := Prod.snd) ((subst_map ..).symm.trans
            (congrArg (liftPk (S := C.suite N)) (hL.pk ..))) fun ⟨l, o⟩ => ?_
          cases o
          · rfl
          · exact _root_.map_bind ..
      · erw [if_pos fun h : _ ∧ _ => h1 h.1]
        cases (C.seeding N).keyProver t with
        | none => rfl
        | some r => dsimp only; rw [if_pos h1]; rfl
    · rw [if_pos h2]; erw [if_pos fun h : _ ∧ _ => h2 h.2]; rfl

include hL in
theorem snd_keyGenOn (ts) : Prod.snd <$> keyGenOn L ts = (C.seeding N).lift
    (firstSome (fun a => Option.map (a, ·) <$> (C.seeding N).keyAttempt (ts a)) (List.finRange _)) := by
  simp only [keyGenOn, Seeding.lift, ← subst_map, snd_firstL, ← snd_keyAttempt hL, Functor.map_map]
  rfl

include hL in
theorem snd_keyGen (s) : Prod.snd <$> keyGen L s = (C.seeding N).keyGen s := by
  exact (_root_.map_bind ..).trans (congrArg _ (funext (snd_keyGenOn hL)))

include hL in
theorem snd_attempt (ck tag inputs h x t) :
    (fun o => o.2.map fun o => (o.1, (⟨ck.kid, tag, inputs, o.1.ct, C.sel (t (.inl ())),
      (C.suite N).blindOf ((C.suite N).slotX x (C.sel (t (.inl ())))) (P.slots o.2.w)⟩ :
        (C.suite N).ClientState))) <$>
      attempt L ck tag h ((C.suite N).slotX x (C.sel (t (.inl ())))) t =
    (C.seeding N).blindAttempt ck tag inputs h x t := by
  classical
  unfold attempt Seeding.blindAttempt
  dsimp only
  erw [show (C.seeding N).enc h ((C.suite N).slotX x ((C.seeding N).sel t)) t =
    C.enc N h ((C.suite N).slotX x (C.sel (t (.inl ())))) t from rfl]
  cases C.enc N h ((C.suite N).slotX x (C.sel (t (.inl ())))) t with
  | none => rfl
  | some c =>
    dsimp only
    cases (C.seeding N).prover t with
    | none => rfl
    | some r =>
      dsimp only
      refine map_bind_of (f := Prod.snd) (hL.cl ..) fun ⟨l, o⟩ => ?_
      cases o
      · rfl
      · dsimp only; split_ifs <;> rfl

include hL in
theorem count_blindOn (ck tag inputs ts) : Prod.map Prod.fst id <$> blindOn L ck tag inputs ts =
    (C.seeding N).blindOn ck tag inputs ts := by
  classical
  unfold blindOn Seeding.blindOn
  simp only [_root_.map_bind]
  congr 1; funext r
  erw [show (C.suite N).H.toH r = C.hashes.toH r from rfl]
  cases C.hashes.toH r with
  | none => rfl
  | some h =>
    simp only [_root_.map_bind]
    congr 1; funext x
    by_cases hx : ∃ i, x i = 0
    · erw [if_pos hx, if_pos hx]; rfl
    · erw [if_neg hx, if_neg hx]
      refine (map_bind_of (f := Prod.map Prod.fst id) (k' := pure) ?_ fun _ => rfl).trans (bind_pure _)
      refine (subst_map ..).symm.trans (congrArg (liftCl (S := C.suite N)) ?_)
      exact (count_firstL _ ts).trans (congrArg (firstSomeN · ts) (funext fun t =>
        (Functor.map_map ..).trans (snd_attempt hL ck tag inputs h x t)))

include hL in
/-- Blind returns the same result after the same number of attempts. -/
theorem count_blind (ck info inputs rnd) : Prod.map Prod.fst id <$> blind L W ck info inputs rnd =
    (C.seeding N).wBlind W ck info inputs rnd := by
  unfold blind wBlind
  cases partialInv W.tag info <;> cases partialInv W.inputs inputs <;> try rfl
  simp only [Seeding.blindN, _root_.map_bind, Seeding.lift, Functor.map_map]
  congr 1; funext ts
  erw [← count_blindOn hL, subst_map, Functor.map_map]; rfl

theorem val_evaluate (H) (k info input) : (Prod.snd <$> evaluate W k info input).val H =
    ((C.seeding N).wPrf W k.kid k.coins.k info input).val H := by
  classical
  unfold evaluate wPrf
  rcases partialInv W.tag info with _ | t
  · rfl
  simp only [val_map, val_lift]
  erw [val_bind, val_hash, Option.bind_some]
  rcases partialInv W.input input with _ | i
  · dsimp only; split <;> rfl
  simp only [val_lift, prf]
  erw [val_bind, val_hash, Option.bind_some]
  erw [show ∀ r, (C.suite N).H.toH r = C.hashes.toH r from fun _ => rfl]
  cases C.hashes.toH (induced H (.inl (.ht k.kid t))) with
  | none => rfl
  | some h =>
    dsimp only
    erw [val_bind, val_hash, Option.bind_some, val_bind, val_hash, Option.bind_some]
    split_ifs with h1 h2 h3 h4 h5
    all_goals first | rfl | (exfalso; tauto)

include hL in
theorem val_keyGenLoad (H) (s) :
    (Prod.snd <$> keyGenLoad L s).val H = ((C.seeding N).keyGen s).val H := by
  refine Eq.trans ?_ ((val_map H (keyGen L s) Prod.snd).symm.trans (congrArg _ (snd_keyGen hL s)))
  rw [keyGenLoad]
  simp only [val_map, val_bind]
  rcases (keyGen L s).val H with _ | ⟨l, _ | k⟩
  · rfl
  · rfl
  · simp only [Option.bind_some, loadSk, val_map, val_lift]; rfl

theorem det_wPrf (kid k info input) : ((C.seeding N).wPrf W kid k info input).Det := by
  classical
  unfold wPrf
  cases partialInv W.tag info <;> cases partialInv W.input input <;> try exact .pure _
  refine Det.subst (Det.bind (Det.ask _) fun r => ?_) fun q => ?_
  · split
    · refine (Det.ask _).bind fun _ => ?_
      dsimp only; split_ifs
      exacts [.pure _, (Det.ask _).map _]
    · exact .pure _
  · rcases q with (_ | _ | _ | _ | _ | _) | _
    all_goals first | exact Det.ask _ |
      exact (Det.ask _).bind fun _ => (Det.ask _).bind fun _ => Det.ask _

theorem val_verify (H) (k info input out) : (Prod.snd <$> verify W k info input out).val H =
    (Prod.snd <$> (attempts W).verify k info input out).val H := by
  classical
  have key : ∀ o, ((C.seeding N).wPrf W k.kid k.coins.k info input).val H = some o →
      (Prod.snd <$> (attempts W).verify k info input out).val H
        = some (decide (o.map encD = some out)) := fun o e => by
    simp only [attempts, val_map, e]; rfl
  obtain ⟨o, ho⟩ := (det_wPrf W k.kid k.coins.k info input).eval_pure H
  replace ho := (det_wPrf W _ _ _ _).val_of_eval ho
  rw [key o ho]
  unfold verify
  rcases ht : partialInv W.tag info with _ | t
  · simp only [wPrf, ht] at ho; cases ho; rfl
  rcases hi : partialInv W.input input with _ | i
  · simp only [wPrf, ht, hi] at ho; cases ho; rfl
  rcases hd : partialInv encD out with _ | d
  · have : ¬ o.map encD = some out := by
      rintro e
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 e
      simp [partialInv] at hd
    simp [this]
  simp only [val_map, val_bind, val_lift, val_hash, Option.bind_some]
  split
  · simp [ho]
  · rename_i hn
    simp only [wPrf, ht, hi, val_lift, prf, val_bind, val_hash, Option.bind_some] at ho
    split at ho
    · rename_i h e; exact absurd e (hn h)
    · cases ho; rfl

include hL in
theorem parties_results : SameResults (parties L W) (attempts W) where
  keyGen H s := (val_keyGenLoad hL H s).trans (congrArg (val H)
    ((Functor.map_map (fun x => (0, x)) Prod.snd _).trans (id_map _)).symm)
  validate _ := by simp [parties, attempts]
  load _ := by simp [parties, attempts]
  blind := count_blind hL W
  blindEval _ _ _ := by simp [parties, attempts]
  finalize _ _ := by simp [parties, attempts]
  evaluate H k t x := (val_evaluate W H k t x).trans (congrArg (val H)
    ((Functor.map_map (fun x => (0, x)) Prod.snd _).trans (id_map _)).symm)
  verify := val_verify W

end Leak
end Sylvanite
