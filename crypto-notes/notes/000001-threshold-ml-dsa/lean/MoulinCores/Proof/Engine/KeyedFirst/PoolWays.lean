import MoulinCores.Proof.Engine.KeyedFirst.Plan
import MoulinCores.Proof.Engine.Keyed.Streams
import MoulinCores.Proof.Engine.KeyedFirst.PoolFunc
import MoulinCores.Proof.Engine.Keyed.Tools

/-! # First kind on keys: the second middle game under a fixed table of pools, and code above other pools -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled Unseen
open MoulinCores.Wire.First (Label Lot Twin Table With look cover)
open MoulinCores.Wire (Rings)
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts inCode calls_hosting calls_port calls_none)
open Run.Keyed (Below passed starPr)
open SeedEngine.Keyed (answering)
open SeedEngine.Keyed.Proof

theorem send_via {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (g : (c : Q) → Prog Q' A' (A c))
    (c t n j) (l : Label R) (pad hand keys) : (send panel c t n j l pad hand keys).via (raise g) =
      send panel c t n j l (fun i => (pad i).via (raise g)) (fun i y => (hand i y).via (raise g)) (keys.via (raise g)) := by
  have last (ξ m) : (cover c ξ j l m : With (R := R) Q A _).via (raise g) = cover c ξ j l m := by cases l <;> rfl
  cases l <;> simp only [send, via_bind, via_each, via_ite, via_pure, via_map, last, if_true, Bool.false_eq_true, if_false, pure_bind]

variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α β : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (π : F.Dg → F.Pool)
section Via
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (g : (c : Q) → Prog Q' A' (A c))
theorem port_via (x : Prog Q A α) : (port (F := F) x).via (raise (raise g)) = port (x.via g) := by
  simp only [port, via_via, outer, via_call, raise]
theorem asked_via (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)) (s j i z) :
    (asked L Z w pad s j i z).via (raise (raise g)) = asked L Z w (fun z => (pad z).via g) s j i z := by
  simp only [asked, via_ite, port_via, via_pure]
theorem sendOn_via (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)) (points key u r j l) : (sendOn panel L Z w pad points key u r j l).via (raise (raise g)) =
    sendOn panel L Z w (fun z => (pad z).via g) (fun u j κ => (points u j κ).via (raise (raise g))) key u r j l := by
  have a (i a c d) : (padFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) a c d l).via (raise (raise g)) =
      padFor (m := First.Code F Q' A') (asked L Z w (fun z => (pad z).via g) u.1.2.1 j i) a c d l := by cases l <;> exact asked_via ..
  have b (i a a' c d n y) : (handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) a a' c d n y).via (raise (raise g)) =
      handFor (m := First.Code F Q' A') (asked L Z w (fun z => (pad z).via g) u.1.2.1 j i) a a' c d n y := by cases y <;> exact asked_via ..
  have s (c t n d e k) : (send panel c t n j l (fun i => padFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) s(j, i) c d l)
      (fun i => handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) i j c e k) (port (pad (.own j d)))).via (raise (raise g)) =
      send panel c t n j l (fun i => padFor (m := First.Code F Q' A') (asked L Z w (fun z => (pad z).via g) u.1.2.1 j i) s(j, i) c d l)
        (fun i => handFor (m := First.Code F Q' A') (asked L Z w (fun z => (pad z).via g) u.1.2.1 j i) i j c e k) (port ((pad (.own j d)).via g)) :=
    (send_via ..).trans (by simp only [a, b, port_via])
  cases l
  all_goals refine (via_bind ..).trans (congrArg₂ (· >>= ·) rfl (funext fun T => ?_))
  · exact (via_map ..).trans (congrArg _ (s ..))
  · exact (via_map ..).trans (congrArg _ (s ..))
  all_goals exact (via_bind ..).trans (congrArg _ (funext fun b => (via_map ..).trans (congrArg _ (s ..))))
theorem giveOn_via (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)) (points key u c j y) : (giveOn panel L Z w pad points key u c j y).via (raise (raise g)) =
    giveOn panel L Z w (fun z => (pad z).via g) (fun u j κ => (points u j κ).via (raise (raise g))) key u c j y := by
  have b (i a a' c d n) : (handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) a a' c d n y).via (raise (raise g)) =
      handFor (m := First.Code F Q' A') (asked L Z w (fun z => (pad z).via g) u.1.2.1 j i) a a' c d n y := by cases y <;> exact asked_via ..
  simp only [giveOn, via_bind, via_ite, via_pure, via_each, b]
/-- A way, with its calls answered by `g`. -/
def Way.via (W : Way Z Q A) : Way Z Q' A' :=
  ⟨fun c => (W.emb c).via g, fun j m => (W.peek j m).via g, fun k u r j l => (W.send k u r j l).via (raise (raise g)), fun k u c j y => (W.give k u c j y).via (raise (raise g))⟩
theorem lifted_via (e : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) (x : First.Code F (F.setting C C').Both (Both.Ans _) α) :
    (lifted e x).via (raise (raise g)) = lifted (fun c => (e c).via g) x := by
  rw [lifted, lifted, via_via]; congr; funext c
  rcases c with (_ | _) | _
  exacts [port_via .., rfl, rfl]
theorem host_via (W : Way Z Q A) (key c u) :
    (hostBy panel X L opens Z w ν N key W c u).via (raise (raise g)) = hostBy panel X L opens Z w ν N key (W.via Z g) c u := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, y⟩ | _ | _ | _) | _ <;> simp only [hostBy, via_map, lifted_via] <;> try rfl
  · simp only [collectBy, via_bind, via_ite, lifted_via, port_via, via_pure]; rfl
  · simp only [lateBy, via_ite, via_bind, via_via]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    congr 1
    · congr; funext c; rcases c with _ | _ <;> rfl
    funext r
    split
    · rw [via_bind]; rfl
    · rfl
    · rfl
  · simp only [depositBy]
    split
    exacts [via_map .., rfl]
  · simp only [answerBy]
    split
    · rw [via_ite, via_map]; rfl
    · rfl
theorem inner_via (W : Way Z Q A) {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig)) :
    (inner panel X L opens Z w ν N W show' P).via (raise (raise g)) = inner panel X L opens Z w ν N (W.via Z g) show' P := by
  simp only [inner, via_bind, via_sample, via_serve, via_accepts', via_pure, host_via]
  rfl
end Via
/-- The call for a value under a hidden key. -/
abbrev lowPad (z : Pad p F.Dg) : Prog _ (Low F C C') (z.Val F.rings) := call (R := Low F C C') (.inr z)
/-- The points under the table `π`. -/
def pointsAt (u : Full Z) (j : p.Party) (κ : Name) : First.Code F _ (Low F C C') (Held F.rings) :=
  pure (held (piecesOf X u.1.2.2 j κ (π ((u.1.2.2.name κ.1).getD (Classical.arbitrary _)))) j)
/-- The second middle game under this table. -/
def fixed : Way Z _ (Low F C C') where
  emb c := call (R := Low F C C') (.inl c)
  peek _ _ := pure none
  send := sendOn panel L Z w lowPad (pointsAt X Z π)
  give := giveOn panel L Z w lowPad (pointsAt X Z π)
theorem middle_via : (middle panel X L Z w).via Z (answering π) = fixed panel X L Z w π := by
  simp only [Way.via, middle, sendOn_via, giveOn_via]
  rfl

/-! ## Code above other pools -/
/-- The tables of values under keys, of `H` and of the oracles after the message, above the functionality. -/
def tabled := Common.under (Common.under (Common.under (passed X) (keeps fun z : Pad p F.Dg => unif (z.Val F.rings))) (keeps fun _ : Bytes => unif Out)) (keeps (Table.law (R := F.rings)))
/-- On each path the code makes no late or early read, and the result and the last state meet `Φ`. -/
def Trace (Φ : α → Below X → Prop) : First.Code F _ (Low F C C') α → Below X → Prop
  | .ret a, u => Φ a u
  | .draw l k, u => ∀ b ∈ l.support, Trace Φ (k b) u
  | .ask (.inl (.inl (.inl c))) k, u => isPeek c = false ∧ ∀ r ∈ (passed X c u).support, Trace Φ (k r.1) r.2
  | .ask (.inl (.inl (.inr _))) k, u | .ask (.inl (.inr _)) k, u | .ask (.inr _) k, u => ∀ r, Trace Φ (k r) u
variable {X}
theorem Trace.couple {Φ : α → Below X → Prop} {x u} (h : Trace X Φ x u) (g : Unseen.Good X u.1) (T T₁ T₂) :
    Coupled (fun a b => a.1 = b.1 ∧ a.2 = (b.2.1, b.2.2.1, b.2.2.2.1, setBelow π b.2.2.2.2) ∧ Unseen.Good X b.2.2.2.2.1 ∧ Φ b.1 b.2.2.2.2) 1 0
      (lawWith (tabled X) x (T, T₁, T₂, setBelow π u)) (lawWith (tabled X) x (T, T₁, T₂, u)) := by
  induction x generalizing u T T₁ T₂ with
  | ret a => exact Coupled.pure ⟨rfl, rfl, g, h⟩
  | draw l k ih => exact coupled_binds l fun b hb => ih b (h b hb) g _ _ _
  | ask c k ih =>
    rw [ask_eq, lawWith_call_seq, lawWith_call_seq]
    rcases c with ((c | z) | z) | z <;> simp only [tabled, under_inl, under_inr, PMF.bind_map]
    · obtain ⟨e, g'⟩ := passed_pool π g c h.1
      rw [e, PMF.bind_map]
      exact coupled_binds _ fun r hr => ih r.1 (h.2 r hr) (g' r hr) _ _ _
    all_goals exact coupled_binds _ fun r _ => ih r.1 (h _) g _ _ _
theorem Trace.bind {Φ : α → Below X → Prop} {Ψ : β → Below X → Prop} {x u} {f : α → First.Code F _ (Low F C C') β} (h : Trace X Φ x u)
    (hf : ∀ a v, Φ a v → Trace X Ψ (f a) v) : Trace X Ψ (x >>= f) u := by
  induction x generalizing u with
  | ret a => exact hf a u h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask c k ih =>
    rcases c with ((c | z) | z) | z
    · exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
    all_goals exact fun r => ih r (h r)
/-- A call of the functionality. -/
def isFunc : (F.setting C C').Both ⊕ Pad p F.Dg → Bool := Sum.isLeft
theorem trace_quiet {Φ : α → Prop} {x : First.Code F _ (Low F C C') α} (h : x.Calls (inCode isFunc) 0) (l : Leaves Φ x) (u) :
    Trace X (fun a v => v = u ∧ Φ a) x u := by
  induction x with
  | ret a => exact ⟨rfl, l⟩
  | draw d k ih => exact fun b _ => ih b (h b) (l b)
  | ask c k ih =>
    rcases c with ((c | z) | z) | z
    · exact absurd h.1 (Nat.not_succ_le_zero 0)
    all_goals exact fun r => ih r (h.2 r) (l r)
theorem trace_lifted {Φ : α → Below X → Prop} {x u} (h : Walk X Φ x u) (n : x.Calls (inCode isPeek) 0) :
    Trace X Φ (lifted (fun c => call (R := Low F C C') (.inl c)) x) u := by
  induction x generalizing u with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb) (n b)
  | ask c k ih =>
    rcases c with (c | z) | z
    · have e : isPeek c = false := by simpa using n.1
      exact ⟨e, fun r hr => ih r.1 (h r hr) (by simpa [e] using n.2 r.1)⟩
    all_goals exact fun r => ih r (h r) (n.2 r)
variable (X)
theorem common_unread (key c u) : (common (RB := RB) panel X L opens Z w ν N key c u).Calls (inCode isPeek) 0 :=
  (Calls.serve (k := 1) (o := fun _ => false) (m := 0) (calls_hosting panel N ν (barePorts F C C') (c := fun _ => false) (fun _ _ _ => Calls.call_zero rfl _)
    (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _)
    (fun _ _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _) key) (Calls.none _ 0) _).map
theorem quiet_via (x : First.Code F _ (Pad.Val (D := F.Dg) F.rings) α) : (x.via (raise (raise (lowPad (C := C) (C' := C'))))).Calls (inCode isFunc) 0 :=
  Run.Stack.via_none (by rintro ((_ | _) | _) <;> exact Calls.call_zero rfl 0) x 0
theorem fixed_send (key u r j l) : ((fixed panel X L Z w π).send key u r j l).Calls (inCode isFunc) 0 := by
  have := quiet_via (C := C) (C' := C') (sendOn panel L Z w call
    (fun u j κ => pure (held (piecesOf X u.1.2.2 j κ (π ((u.1.2.2.name κ.1).getD (Classical.arbitrary _)))) j)) key u r j l)
  rwa [sendOn_via] at this
theorem fixed_give (key u c j y) : ((fixed panel X L Z w π).give key u c j y).Calls (inCode isFunc) 0 := by
  have := quiet_via (C := C) (C' := C') (giveOn panel L Z w call
    (fun u j κ => pure (held (piecesOf X u.1.2.2 j κ (π ((u.1.2.2.name κ.1).getD (Classical.arbitrary _)))) j)) key u c j y)
  rwa [giveOn_via] at this

end MoulinCores.Run.First.Keyed
