import Rime.Correctness.Statement
import Common.Hops.Proof.Eval
import Common.Tools.Encoding
/-! # The steps of a signer on one table of the oracles -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Common.Hop Shared.Games Rime.Model Rime.Masked
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf sampleInBall w1Encode take

/-! ## Programs on a table -/
section
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z}
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_via {h : (z : Z') → Prog Z V (V' z)} {g' : (z : Z') → V' z} (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z' V' α) :
    fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind (h z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
/-- On the table g the program p can return a. -/
def May (g : (z : Z) → V z) (p : Prog Z V α) (a : α) : Prop := a ∈ (fixed g p).support
theorem may_bind {p : Prog Z V α} {f : α → Prog Z V β} {b} : May g (p >>= f) b ↔ ∃ a, May g p a ∧ May g (f a) b := by
  rw [May, fixed_bind, PMF.mem_support_bind_iff]; rfl
theorem may_pure {a b : α} : May g (pure a) b ↔ b = a := PMF.mem_support_pure_iff ..
theorem may_sure {p : Prog Z V α} (h : NoDraw p) {a} : May g p a ↔ a = eval g p := by
  rw [May, fixed_eval g h, PMF.mem_support_pure_iff]
theorem eval_ite (c : Prop) [Decidable c] (p q : Prog Z V α) : eval g (if c then p else q) = if c then eval g p else eval g q := by
  split <;> rfl
theorem nd_ite (c : Prop) [Decidable c] {p q : Prog Z V α} (hp : NoDraw p) (hq : NoDraw q) : NoDraw (if c then p else q) := by
  split <;> assumption
theorem nd_elim {o : Option β} {p : Prog Z V α} {q : β → Prog Z V α} (hp : NoDraw p) (hq : ∀ b, NoDraw (q b)) : NoDraw (o.elim p q) := by
  cases o; exacts [hp, hq _]
variable {H : Bytes → Prog Z V Out} {φ : Bytes → Out}
theorem nd_digest (h : ∀ y, NoDraw (H y)) (k m) : NoDraw (digest H k m) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem nd_steer (h : ∀ y, NoDraw (H y)) (A t n mu w) : NoDraw (steer H A t n mu w) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
/-- μ on the table φ of the hash. -/
def muAt (φ : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (φ (take 64 (φ k.encode) ++ m))
/-- The pick that the candidate w₁ gives. -/
def pickOf (φ : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Pick :=
  ⟨mu ++ w1Encode w1, take 48 (φ (mu ++ w1Encode w1)), sampleInBall (φ (take 48 (φ (mu ++ w1Encode w1))))⟩
/-- Steer on the table φ. -/
def steerAt (φ : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : ℕ) (mu : Bytes) (w : Vec 6 Fq) : Option Pick :=
  (choose n t (cells A n w) fun j => (pickOf φ mu ((cells A n w).w1 j)).c).map fun j => pickOf φ mu ((cells A n w).w1 j)
theorem eval_digest (h : ∀ y, eval g (H y) = φ y) (k m) : eval g (digest H k m) = muAt φ k m := by
  simp only [digest, eval_bind, eval_pure, h, muAt]
theorem eval_steer (h : ∀ y, eval g (H y) = φ y) (A t n mu w) : eval g (steer H A t n mu w) = steerAt φ A t n mu w := by
  simp only [steer, eval_bind, eval_each, eval_map, eval_pure, h, steerAt, pickOf]
theorem least_mem {l : List α} {f : α → ℤ} {x : α} (h : least l f = some x) : x ∈ l := by
  have : ∀ (l : List α) (b : Option α), l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) b = some x →
      x ∈ l ∨ b = some x := fun l => by
    induction l with
    | nil => exact fun b e => .inr e
    | cons a l ih =>
      intro b e
      obtain e | e := ih _ e
      · exact .inl (.tail _ e)
      · cases b with
        | none => cases e; exact .inl (.head _)
        | some b => simp only [Option.elim_some, Option.some.injEq] at e; split_ifs at e <;> subst e <;> simp
  exact (this l none h).resolve_right nofun
theorem choose_passes {n t C c j} (h : choose n t C c = some j) : admissible (c j) := by
  unfold choose at h
  exact (List.mem_filter.1 (least_mem h)).2
/-- A pick is that of one candidate, its challenge passes the filter, and the coordinator finds this candidate again. -/
theorem pick_facts {A t n mu w y} (h : steerAt φ A t n mu w = some y) : ∃ j, y = pickOf φ mu ((cells A n w).w1 j) ∧ admissible y.c ∧
    complete (cells A n w) mu y = some ⟨y, shiftOf (cells A n w).shift, (cells A n w).w1 j⟩ := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨j, rfl, choose_passes hj, ?_⟩
  generalize cells A n w = C
  obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true rfl⟩ :
    ((List.finRange 8).find? fun j' => decide ((pickOf φ mu (C.w1 j)).point = mu ++ w1Encode (C.w1 j'))).isSome)
  have := List.find?_some e
  rw [decide_eq_true_eq] at this
  rw [complete, e, Option.map_some, w1Encode_injective (List.append_cancel_left this)]
end

/-! ## One signer -/
variable {ρ : Row} {W : World ρ.n} (τ : (z : Ora (Model.signer ρ W)) → z.Ans)
/-- The answers that a signer's steps get: the table, and F under its own keys. -/
def hand (a : Held (Model.setting ρ W)) : (y : Ask (Model.setting ρ W) (Masked.Point ρ W)) → y.Reply Masked.Point.Ans
  | .h y => τ (.s y) | .f y => τ (.f y) | .own u => W.prf.use a.rootKey u | .pair j u => W.prf.use (a.pairKeys j) u
theorem fixed_hand {α : Type} (a : Held (Model.setting ρ W)) (q : Z ρ W α) :
    fixed τ (q.via (a.answer (T := Model.signer ρ W))) = fixed (hand τ a) q := fixed_via (fun z => by cases z <;> rfl) q
variable (g : Group (Model.setting ρ W)) (a : Held (Model.setting ρ W))
/-- The values of a Commit. -/
def vals (hd : Dig) (salt : Key) : Values ρ := eval (hand τ a) (values g a.toShare hd salt)
theorem nd_values (b : Share (Model.setting ρ W)) (hd salt) : NoDraw (values g b hd salt) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_call _))
    fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem vals_commit (hd salt) :
    τ (.s (.commit g.gid a.i (vals τ g a hd salt).sd)) = ((vals τ g a hd salt).commit, (vals τ g a hd salt).pad) := by
  have : ∃ x₁ x₂ x₃, vals τ g a hd salt =
      ⟨x₁, x₂, x₃, Prod.fst (τ (.s (.commit g.gid a.i x₃))), Prod.snd (τ (.s (.commit g.gid a.i x₃)))⟩ := by
    simp only [vals, values, eval_bind, eval_pure]; exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, e⟩ := this; rw [e]
theorem vals_label (hd salt k) : (vals τ g a hd salt).nonce k = gaussianSample (32 * ρ.V, 1) (ρ.V, 1)
    (W.prf.use a.rootKey (.nonce (τ (.s (.nonce (τ (.s (.token g.gid a.i hd salt))) k))))) := by
  simp only [vals, values, eval_bind, eval_pure, eval_each, eval_map]; rfl
variable {τ g a} {s : Store ρ W}
theorem offer_may {o} (h : May (hand τ a) (session g a.toShare .offer s) o) : ∃ hd, o.1 = some hd ∧ o.2.1.offered hd := by
  obtain ⟨hd, -, e⟩ := may_bind.1 h
  rw [may_pure.1 e]; exact ⟨hd, rfl, update_self ..⟩
theorem commit_may {hd salt o} (e : s.offered hd) (h : May (hand τ a) (session g a.toShare (.commit hd salt) s) o) :
    let v := vals τ g a hd salt
    (o.1 = none ∧ ∃ k, v.nonce k = none) ∨ ∃ hd', o.1 = some (v.commit, fun k =>
      (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd') ∧ (∀ k, (v.nonce k).isSome) ∧ o.2.1.committed hd = some v ∧
      o.2.1.offered hd' := by
  rw [session, if_pos e] at h
  obtain ⟨v, hv, h⟩ := may_bind.1 h
  obtain rfl := (may_sure (nd_values g _ hd salt)).1 hv
  split at h
  · next n =>
    obtain ⟨hd', -, e⟩ := may_bind.1 h
    rw [may_pure.1 e]; exact .inr ⟨hd', rfl, n, update_self .., update_self ..⟩
  · next n => rw [may_pure.1 h]; exact .inl ⟨rfl, by simpa only [not_forall, Option.not_isSome_iff_eq_none, vals] using n⟩
/-- What Reveal binds. -/
def content (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (g : Group (Model.setting ρ W)) (S : SignerSet (Model.setting ρ W))
    (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (m : Bytes) : Session ρ W :=
  let mu := muAt (fun y => τ (.f y)) g.pk m; ⟨S, mu, τ (.s (.session g.gid mu S (cms ·) sum)), cms, sum⟩
theorem reveal_may {hd v S cms sum ctx msg o} (e : s.committed hd = some v) (m : a.i ∈ S.1) (l : List.length ctx < 256)
    (c : cms a.i = v.commit) (h : May (hand τ a) (session g a.toShare (.reveal hd S cms sum ctx msg) s) o) :
    let x := content τ g S cms sum (format ctx msg)
    o.1 = some v.sd ∧ o.2.1.revealed hd = some (v, x) ∧ o.2.2 = [.bind S x.ssid (format ctx msg)] ∧ o.2.1.offered = s.offered := by
  simp only [session, e] at h
  rw [if_pos ⟨m, l⟩, if_pos c] at h
  obtain ⟨mu, hmu, h⟩ := may_bind.1 h
  rw [may_sure (nd_digest (H := fips) (fun _ => noDraw_call _) _ _), eval_digest (φ := fun y => τ (.f y)) fun _ => rfl] at hmu
  subst hmu
  obtain rfl := (may_sure (by exact fun _ => trivial)).1 h
  exact ⟨rfl, update_self .., rfl, rfl⟩

/-! ## Sign, and Sign with Respond -/
section
variable (b : Share (Model.setting ρ W))
theorem nd_masks (S lab) : NoDraw (masks b S lab) :=
  noDraw_bind (noDraw_each fun _ => nd_ite _ (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial
theorem nd_share (S v X k c) : NoDraw (share b S v X k c) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
  nd_ite _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (nd_masks _ _ _) fun _ => trivial) trivial
theorem nd_picks (c pad) : NoDraw (picks g (fips (ρ := ρ) (W := W)) c pad) := noDraw_each fun _ => nd_steer (fun _ => noDraw_call _) ..
theorem nd_sign (hd sd) : NoDraw (session g b (.sign hd sd) s) := by
  rw [session]; split
  · exact noDraw_bind (noDraw_each fun _ => nd_ite _ (noDraw_call _) trivial) fun _ => nd_ite _ (noDraw_bind (nd_picks ..) fun _ =>
      nd_ite _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => nd_elim trivial fun _ => nd_share _ _ _ _ _ _)
        fun _ => trivial) trivial) trivial
  · trivial
theorem nd_signStep (hd sd f) : NoDraw (Flags.signStep g b hd sd s f) := by
  rw [Flags.signStep]; split
  · exact noDraw_bind (noDraw_each fun _ => nd_ite _ (noDraw_call _) trivial) fun _ => nd_ite _ (noDraw_bind (nd_picks ..) fun _ =>
      nd_ite _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => nd_elim trivial fun _ =>
        noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) fun _ => trivial) trivial) trivial
  · trivial
theorem nd_respond (hd want f) : NoDraw (Flags.respondStep b hd want f) := by
  rw [Flags.respondStep]; split
  · exact nd_ite _ (noDraw_bind (noDraw_each fun _ => nd_elim trivial fun _ => noDraw_map _
      (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (nd_masks ..) fun _ => trivial)) fun _ => trivial) trivial
  · trivial
variable (h : (y : Ask (Model.setting ρ W) (Masked.Point ρ W)) → y.Reply Masked.Point.Ans)
theorem share_eq (S v X k c) : eval h (share b S v X k c) =
    if eval h (Flags.flag b S v X k c) then some (eval h (Flags.response b S v X k c)) else none := by
  simp only [share, Flags.flag, Flags.response, eval_bind, eval_pure, eval_ite]
theorem sign_pair (hd sd) (f : Dig → Option (Flags.Flagged ρ W)) :
    let o := eval h (Flags.signStep g b hd sd s f); let o' := eval h (session g b (.sign hd sd) s)
    o.1 = Option.map (fun z k => Option.isSome (z k)) o'.1 ∧ (o.2.1.1, o.2.2) = o'.2 ∧ ∀ want : Fin ρ.K → Bool, #{k | want k} ≤ 4 →
      f hd = none ∨ o'.1.isSome →
      (eval h (Flags.respondStep b hd want o.2.1.2)).1 = Option.map (fun z k => if want k then z k else none) o'.1 := by
  have none' (want) (e : f hd = none ∨ (none : Option (Fin ρ.K → Option (Vec 5 Fq))).isSome) :
      (eval h (Flags.respondStep b hd want f)).1 = none := by rw [Flags.respondStep, e.resolve_right nofun]; rfl
  rw [Flags.signStep, session]
  cases s.revealed hd with
  | none => exact ⟨rfl, rfl, fun want _ e => none' want e⟩
  | some vc =>
    obtain ⟨v, c⟩ := vc
    simp only [eval_bind, eval_ite, eval_pure]
    generalize eval h (each ρ.n _) = o
    generalize eval h (picks g fips c _) = pk
    generalize eval h (Masked.H _) = lb
    split_ifs
    · have z : eval h (each ρ.K fun k => (pk k).elim (pure none) fun y => share b c.S v lb k y.c) = fun k => (pk k).bind fun y =>
          if eval h (Flags.flag b c.S v lb k y.c) then some (eval h (Flags.response b c.S v lb k y.c)) else none := by
        rw [eval_each]; funext k; cases pk k; exacts [rfl, share_eq ..]
      have fl : eval h (each ρ.K fun k => (pk k).elim (pure false) fun y => Flags.flag b c.S v lb k y.c) = fun k =>
          (pk k).elim false fun y => eval h (Flags.flag b c.S v lb k y.c) := by
        rw [eval_each]; funext k; cases pk k <;> rfl
      rw [z, fl]
      refine ⟨congrArg some (funext fun k => ?_), congrArg (fun l => (_, [Note.answer c.ssid l])) (List.filterMap_congr fun k _ => ?_),
        fun want l _ => ?_⟩
      · beta_reduce
        cases pk k with
        | none => rfl
        | some y => simp only [Option.elim_some, Option.bind_some]; split_ifs with u <;> simp [u]
      · beta_reduce
        cases pk k with
        | none => rfl
        | some y => simp only [Option.elim_some, Option.bind_some]; split_ifs with u <;> simp [u, Option.filter]
      · simp only [Flags.respondStep, update_self, if_pos l, eval_bind, eval_pure, eval_each, Option.map_some]
        refine congrArg some (funext fun k => ?_)
        cases pk k with
        | none => simp
        | some y =>
          simp only [Option.elim_some, Option.bind_some]
          cases eval h (Flags.flag b c.S v lb k y.c) <;> cases want k <;> simp [Option.filter]
    all_goals exact ⟨rfl, rfl, fun want _ e => none' want e⟩
end
end Rime.Correctness
