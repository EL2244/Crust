import MoulinCores.Proof.Engine.KeyedFirst.KeysAhead

/-! # First kind on keys: the game with `relay` reads no hidden layer key -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps dress unname releases_sender anyDraws)
open Run.Swap (lift serve_quiet aside_serve)
open Run.Stack (Firm Step keysOf derive_eq known_step map_congr_leaves serve_stacked blend)
open Client (Owned)
attribute [local instance] anyDraws
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  {L : Later K} {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} {w : K.Lots Z}
  (ν : Vec 5 Short → PMF Pair) (N : Counts) {o : p.Party → L.Key} (key : Key)
  {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) {pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)}
  {ans : (z : L.Key × Pad p F.Dg) → Prog Q A (z.2.Val F.rings)}
variable (g : K.streams.long.Streams)
theorem open_pair {j i : p.Party} (h : s(j, i) ∉ quiet C) (s : K.Memory Z) : K.known Z (blend Z {L.label} w g) s (.inr (.inl s(j, i))) L.label =
    K.known Z w s (.inr (.inl s(j, i))) L.label := Run.Stack.known_open Z _ w g (fun y => h ((Run.Stack.hidden_pair _).1 y.2)) s
theorem loud {j i : p.Party} (h : i ∈ C) : s(j, i) ∉ quiet C := fun y => (mem_filter.1 y).2.1 i (Sym2.mem_mk_right j i) h
theorem keyAt_blend (s : K.Memory Z) (j) {i} (h : i ∈ C) : keyAt L Z (blend Z {L.label} w g) s j i = keyAt L Z w s j i := by
  rw [keyAt, keyAt, open_pair g (loud h)]
theorem known_congr {R : MoulinCores.Wire.Rings p} {c n j} {l : Label R} {pad pad' hand hand'} (a : ∀ i ∈ C, pad i = pad' i) (b : ∀ i ∈ C, hand i = hand' i) :
    known panel C c n j l pad hand = known panel C c n j l pad' hand' := by
  have x (y : Lot) : ∑ i ∈ (panel c \ p.signers c) ∩ C, hand i y = ∑ i ∈ (panel c \ p.signers c) ∩ C, hand' i y :=
    sum_congr rfl fun i hi => by rw [b i (mem_inter.1 hi).2]
  have y (O : Finset p.Party) : ∑ i ∈ O.erase j ∩ C, signed j i (pad i) = ∑ i ∈ O.erase j ∩ C, signed j i (pad' i) :=
    sum_congr rfl fun i hi => by rw [a i (mem_inter.1 hi).2]
  simp only [known, x, y]
theorem added_congr (t : Notes F C C') {k k' : p.Party → (z : Pad p F.Dg) → z.Val F.rings} (h : ∀ i ∈ C, k i = k' i) (j l) :
    t.added panel L k j l = t.added panel L k' j l := by
  unfold Notes.added
  refine congrArg (Option.elim _ 0) (funext fun r => ?_)
  exact known_congr panel (fun i hi => by rw [h i hi]) fun i hi => by rw [h i hi]
theorem added_blend (t : Notes F C C') (s j l) : t.added panel L (keyAt L Z (blend Z {L.label} w g) s j) j l = t.added panel L (keyAt L Z w s j) j l :=
  added_congr panel t (fun _ hi => keyAt_blend g s j hi) j l
theorem extra_blend (u : Side Z) (j l) : extra panel L Z (blend Z {L.label} w g) u j l = extra panel L Z w u j l := by cases l <;> exact added_blend ..
theorem gift_blend (u : Side Z) (j y) : gift L Z (blend Z {L.label} w g) u j y = gift L Z w u j y := by
  simp only [gift]
  congr 1; funext r
  exact sum_congr rfl fun i hi => by rw [keyAt_blend g _ j (mem_inter.1 hi).2]
theorem asked_blend (s j i) {z : Pad p F.Dg} (h : z.key = .inl s(j, i)) : asked L Z (blend Z {L.label} w g) pad s j i z = asked L Z w pad s j i z :=
  ite_congr rfl (fun _ => rfl) fun y => by
    rw [keysOf, keysOf, open_pair g fun e => y (h ▸ inl_mem_disjSum.2 e)]
theorem way_blend : wayOn panel L Z (blend Z {L.label} w g) emb pad = wayOn panel L Z w emb pad := by
  have a (s j i c d) (l : Label F.rings) : padFor (m := First.Code F Q A) (asked L Z (blend Z {L.label} w g) pad s j i) s(j, i) c d l =
      padFor (m := First.Code F Q A) (asked L Z w pad s j i) s(j, i) c d l := by cases l <;> exact asked_blend g _ _ _ rfl
  have b (s j i c e n) : handFor (m := First.Code F Q A) (asked L Z (blend Z {L.label} w g) pad s j i) i j c e n =
      handFor (m := First.Code F Q A) (asked L Z w pad s j i) i j c e n := funext fun y => by cases y <;> exact asked_blend g _ _ _ (congrArg _ Sym2.eq_swap)
  have c (s j i c e n) (y : Lot) : handFor (m := First.Code F Q A) (asked L Z (blend Z {L.label} w g) pad s j i) j i c e n y =
      handFor (m := First.Code F Q A) (asked L Z w pad s j i) j i c e n y := by cases y <;> exact asked_blend g _ _ _ rfl
  have x : sendOn panel L Z (blend Z {L.label} w g) pad (stored Z) = sendOn panel L Z w pad (stored Z) := by
    funext key u r j l
    simp only [sendOn, extra_blend, a, b]
  have y : giveOn panel L Z (blend Z {L.label} w g) pad (stored Z) = giveOn panel L Z w pad (stored Z) := by
    funext key u c' j y
    simp only [giveOn, gift_blend, c]
  rw [wayOn, wayOn, x, y]
theorem relay_blend {c} (h : Plain c ∨ ∃ j m a, c = .inr (.inl (.collect j m a))) (s) :
    relay (RB := RB) panel X L opens Z (blend Z {L.label} w g) c s = relay panel X L opens Z w c s := by
  have one (c : K.Port B) (h : ∀ j a x, c ≠ .top (.inr (.stream j a x))) : down X opens Z (blend Z {L.label} w g) (call (R := Port.Ans RB) c) s =
      down X opens Z w (call (R := Port.Ans RB) c) s := by
    rw [down, down, serve_call, serve_call, Run.Stack.stack_blend X opens Z _ w g c s.1 fun j a x e => absurd e (h j a x)]
  rcases c with z | (z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, reply⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) | j
  case inr.inl.late | inr.inl.deposit | inr.inl.answer => exact h.elim False.elim (by rintro ⟨_, _, _, ⟨⟩⟩)
  case inr.inl.draw => rw [relay, relay, one (.draw j) nofun]
  case inr.inl.start => rw [relay, relay, Frame.Supply.run, one (.top (.inr (.run (.start j x 0)))) nofun]
  case inr.inl.engine => rw [relay, relay, down, down, Run.Stack.barred_blend]
  case inr.inr =>
    simp only [relay, down, derive_eq, serve_pure, map_pure]
    split <;> simp only [reduceCtorEq, ne_eq]
  all_goals rfl
theorem host_blend (W : Way Z Q A) : hostBy (RB := RB) panel X L opens Z (blend Z {L.label} w g) ν N key W = hostBy panel X L opens Z w ν N key W := by
  funext c u
  have plain (h : Plain c ∨ ∃ j m a, c = .inr (.inl (.collect j m a))) : common (RB := RB) panel X L opens Z (blend Z {L.label} w g) ν N key c u.1 =
      common panel X L opens Z w ν N key c u.1 := by rw [common, common, relay_blend panel X opens g h]
  rcases c with z | (z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, reply⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z) | j
  case inr.inl.late => simp only [hostBy, lateBy, extra_blend]
  case inr.inl.deposit => simp only [hostBy, depositBy, gift_blend]
  case inr.inl.answer => simp only [hostBy, answerBy, extra_blend]
  case inr.inl.collect => simp only [hostBy, collectBy, common, relay]
  all_goals simp only [hostBy]; rw [plain (.inl trivial)]
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
theorem play_blend : playBy panel X L opens Z (blend Z {L.label} w g) ν N (wayOn panel L Z (blend Z {L.label} w g) emb pad) show' P =
    playBy panel X L opens Z w ν N (wayOn panel L Z w emb pad) show' P := by
  simp only [playBy, inner, way_blend, host_blend]; rfl

end MoulinCores.Run.First.Keyed
