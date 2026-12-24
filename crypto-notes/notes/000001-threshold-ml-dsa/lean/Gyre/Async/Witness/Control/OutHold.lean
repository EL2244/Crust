import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Witness.Control.EndsDef
import Gyre.Async.Witness.Control.OutBase

namespace Gyre.Async

namespace Wit

def zeroBody (y : Option (Z × Z)) : Body ℕ Z :=
  let x := List.replicate (if y.isSome then 1 else 3) (0, 0)
  ⟨committee1, y, List.replicate 4 x, List.replicate 4 (.encrypted 0 x)⟩

def forged (k : Z) : Out ℕ Z :=
  ⟨⟨⟨0, .reshare, committee1, 6, 1, lives⟩, [(keygenSid.hd, zeroBody none)]⟩, zeroBody (some (k, k))⟩

def holdForged (rs : List (Committee ℕ)) (r : Committee ℕ) (js : List ℕ) : List (St → List Ac) :=
  [fun _ => .start 0 0 :: rs.map (fun y => .approve 0 (.committee y)) ++
    [.loc 0 (.out (.holdOut (forged 1) r js)), .loc 0 (.out (.holdOut (forged 2) r js))]]

def noneJoined (σ : St) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .joined .. => false
    | _ => true

theorem noneJoined_sound {σ : St} (h : noneJoined σ = true) (s : Sd) : ¬ σ.Joined s := by
  rintro ⟨j, sh, x, hx, hy⟩
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy

def forgedHeld (σ : St) : Bool := outHeld σ (forged 1) && outHeld σ (forged 2) && noneJoined σ

theorem not_of_forged {c : Ctx Z Z ℕ} (hb : c.BitsOk) {σ : St} (h : forgedHeld σ = true) :
    ¬ c.HeldShown σ ∧ ¬ c.OutputsTrue Faults.none σ ∧ ¬ c.OneKey σ := by
  simp only [forgedHeld, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hn⟩ := h
  have k1 := outHeld_sound h1
  have k2 := outHeld_sound h2
  exact ⟨fun hS => noneJoined_sound hn _ (hS _ k1).1, fun hT => noneJoined_sound hn _ (hT hb _ k1).2.1,
    fun hK => absurd ((hK hb).2 _ _ _ _ k1 k2 rfl rfl rfl) (by decide)⟩

theorem fails_of_forged {c : Ctx Z Z ℕ} (hg : c.Good) (hc : PreFree c) (hb : c.BitsOk) {F : Faults}
    {ps : List (St → List Ac)} (h : playK c F ps State.init (fun σ => noLuckIn c σ && forgedHeld σ) = true) :
    c.Fails F c.HeldShown ∧ c.Fails F (c.OutputsTrue Faults.none) ∧ c.Fails F c.OneKey :=
  ⟨fails_of_run hg hc h fun _ k => (not_of_forged hb k).1, fails_of_run hg hc h fun _ k => (not_of_forged hb k).2.1,
    fails_of_run hg hc h fun _ k => (not_of_forged hb k).2.2⟩

theorem cards_need_quorum : ctx.Fails (Faults.only .holdOutShort) ctx.HeldShown ∧
    ctx.Fails (Faults.only .holdOutShort) (ctx.OutputsTrue Faults.none) ∧
    ctx.Fails (Faults.only .holdOutShort) ctx.OneKey :=
  fails_of_forged good preFree bitsOk (ps := holdForged [committee1] committee1 [4]) (by decide +kernel)

theorem cards_need_signatures : ctx.Fails (Faults.only .holdOutUnsigned) ctx.HeldShown ∧
    ctx.Fails (Faults.only .holdOutUnsigned) (ctx.OutputsTrue Faults.none) ∧
    ctx.Fails (Faults.only .holdOutUnsigned) ctx.OneKey :=
  fails_of_forged good preFree bitsOk (ps := holdForged [committee1] committee1 [1, 2]) (by decide +kernel)

abbrev ctxOdd : Ctx Z Z ℕ := ctxE false plan0

def oddCommittee : Committee ℕ := ⟨[3, 5, 6, 0], 1, 3⟩

theorem cards_need_approval : ctxOdd.Fails (Faults.only .holdOutUnapproved) ctxOdd.HeldShown ∧
    ctxOdd.Fails (Faults.only .holdOutUnapproved) (ctxOdd.OutputsTrue Faults.none) ∧
    ctxOdd.Fails (Faults.only .holdOutUnapproved) ctxOdd.OneKey :=
  fails_of_forged goodE preFreeE bitsOkE (ps := holdForged [] oddCommittee [1, 2]) (by decide +kernel)

def oddSid : Sd := ⟨⟨0, .keygen, oddCommittee, 5, 1, [some 7, some 8, some 9, none]⟩, []⟩

def oddGive : List (St → List Ac) :=
  [fun _ => [.start 0 0, .read 0 0 (.opn oddSid)] ++
    ([3, 5, 6].map fun q => .inject 0 q (.give oddSid 4 [(1, 0), (2, 0), (3, 0)])) ++
    [.loc 0 (.out (.decode oddSid [1, 2, 3]))]]

def decodedUnheld (σ : St) : Bool :=
  (σ.procs.any fun x => hasB x fun y => match y with
    | .decoded .. => true
    | _ => false) &&
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .held _ => false
    | _ => true

theorem not_sharesDecoded {c : Ctx Z Z ℕ} {σ : St} (h : decodedUnheld σ = true) :
    ¬ c.SharesDecoded Faults.none σ := by
  simp only [decodedUnheld, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨x, hx, h1⟩, h2⟩ := h
  obtain ⟨y, hy, e⟩ := hasB_sound h1
  cases y <;> simp only [Bool.false_eq_true] at e
  intro hS
  obtain ⟨j, pub, -, hP, -⟩ := hS x hx _ _ hy
  obtain ⟨D, hD⟩ := List.length_eq_one_iff.1 hP.1
  obtain ⟨z, hz, hm⟩ := hP.2.1.1 0 D (by rw [hD]; rfl)
  simpa using h2 z hz _ hm

theorem decoded_needs_approval : ctxOdd.Fails (Faults.only .giveUnapproved) (ctxOdd.SharesDecoded Faults.none) ∧
    ctxOdd.Fails (Faults.only .giveUnapproved) (ctxOdd.DecodedTrue Faults.none) :=
  have h : playK ctxOdd (Faults.only .giveUnapproved) oddGive State.init
      (fun σ => noLuckIn ctxOdd σ && decodedUnheld σ) = true := by decide +kernel
  ⟨fails_of_run goodE preFreeE h fun _ k => not_sharesDecoded k,
    fails_of_run goodE preFreeE h fun _ k hT => not_sharesDecoded k hT.2.1⟩

end Wit

end Gyre.Async
