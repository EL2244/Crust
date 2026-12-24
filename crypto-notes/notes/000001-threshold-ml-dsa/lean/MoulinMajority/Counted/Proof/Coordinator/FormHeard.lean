import MoulinMajority.Counted.Proof.Coordinator.FormTaken
import MoulinMajority.Counted.Proof.Programs.AlgDot
open Cost MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinMajority.Counted.Programs.Wire (wl)
open MoulinMajority.Counted.Programs.Byte (tagOf formOf)
open MoulinMajority.ByteBlame.Road (atN pieceAt)

theorem evOlds [Lends E G k β π] {g : Party G → Y} {r : Cost.Rep Y} (B : Batch l) (h : Ev E v l (wl β) c m)
    (h' : ∀ z : Cost.Held (seatIn l.task), Ev E (pair v z.w) (g z.a) r c' m') : Ev E v g (only l.task.partyList r)
      (Wire.onCode (.comp (Made.code (old_made G)) (.comp (placeCode 1) c)) c') (m + 128 * m' + 2 ^ 17 + π) :=
  (evOnly (inferInstance : Ev E v l.task.partyList _ _ _) fun z e => h' ⟨z.a, z.w, z.ok, old_seats e⟩).le (by simp only [sizes]; omega)
def heardBy (l : Link G) (y : Party G → Option Bytes) (S : List (Party G)) (p : Party G → Option (ByteBlame.Parts G)) : Finding G × (Party G → ByteBlame.Parts G) :=
  (takenBy l y (fun j => ¬ p j = none) S, fun j => (p j).getD [])
theorem heard_eq (y : Party G → Option Bytes) (S : List (Party G)) : heard l y S = heardBy l y S fun j => (y j).bind (ByteBlame.parts l j) := by
  refine Prod.ext (taken_eq.trans (congrArg (takenBy l y · S) ?_)) rfl
  funext j; cases e : y j <;> simp [Option.isSome_iff_ne_none, e]
variable (G) in
theorem heard_forms : Forms G (2 ^ 21) (onLink (G := G) fun β t => Cost.both (words β t) (crew t)) (fun x => heard x.1 x.2.1 x.2.2)
    (fun _ x => Cost.both (found x.1.task.committee) (msgs x.1.task)) heardFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    have P (z : Cost.Held (seatIn x.1.task)) (y : Cost.Held (sized (β + 2 ^ 38) : Cost.Rep Bytes)) := (parts_forms G).call (E := E) (v := pair (pair w z.w) y.w)
      (evOn (x := (z.a, y.a)) h.1.2 inferInstance Ev.want)
    have A := (evOlds (g := fun j => (x.2.1 j).bind (ByteBlame.parts x.1 j)) (r := maybe parted) F.batch (Ev.want (E := E) (v := w) (r := wl β)) fun z => Ev.want).as
      fun _ => only_at F.batch
    apply Ev.mono (r := Cost.both (found x.1.task.committee) (only x.1.task.partyList parted))
    · apply A.keep; intro u p
      rw [heard_eq]
      generalize (fun j => (x.2.1 j).bind (ByteBlame.parts x.1 j)) = y at p ⊢
      have : Has _ y u := ⟨p⟩
      have N (v) : Ev E v ([] : ByteBlame.Parts G) parted _ _ := evNil.as fun _ u => ⟨u, nofun⟩
      have B := (evOlds (g := fun j => ¬ y j = none) (r := sized 2) F.batch (Ev.want (E := E) (v := pair w u) (r := wl β)) fun z => Ev.want).as fun _ => only_at F.batch
      exact ev_pair ((taken_forms G).call (evOn (x := (x.2, fun j => ¬ y j = none)) h.1.2 inferInstance (ev_pair inferInstance B)))
        (evOlds (g := fun j => (y j).getD []) (r := parted) F.batch (Ev.want (E := E) (v := pair w u) (r := wl β)) fun z => Ev.want)
    · exact fun _ q => ⟨q.1, only_at F.batch q.2, fun j u => parts_off F u x.2.1⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem shows_forms : Forms G (2 ^ 18) (onLink (G := G) words) (fun x => ByteBlame.sortMessages x.1 x.2 (Shows x.1)) (fun _ x => found x.1.task.committee) takenFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    have B := (evOlds (g := fun j => ∃ d ∈ x.2 j, Shows x.1 j d) (r := sized 2) h.1.2.1 (Ev.want (E := E) (v := w) (r := wl β))
      fun z => evAs (y := ∃ d ∈ x.2 z.a, d.length = 64 * ((if z.a ∈ x.1.task.rounders then x.1.task.candidates else 0) + (x.1.task.partners z.a).length))
        rfl Ev.want).as fun _ => only_at h.1.2.1
    have O := ((inferInstance : Ev E w x.1.task.partyList _ _ _).fewer (olds_le F.ok)).as fun _ => crew_olds F.ok
    apply Ev.le
    · exact evAs taken_eq ((taken_forms G).call (evOn (x := ((x.2, x.1.task.partyList), fun j => ∃ d ∈ x.2 j, Shows x.1 j d)) h.1.2 inferInstance
        (ev_pair (ev_pair inferInstance O) B)))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem any_forms : Forms G (2 ^ 18) (onLink (G := G) fun β t => Cost.both (words β t) (crew t)) (fun x => ByteBlame.sortMessages x.1 x.2.1 (fun _ _ => True) x.2.2)
    (fun _ x => found x.1.task.committee) takenFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have B := (evOlds (g := fun _ => True) (r := sized 2) h.1.2.1 (Ev.want (E := E) (v := w) (r := wl β)) fun z => ev_true trivial).as fun _ => only_at h.1.2.1
    apply Ev.le
    · exact (taken_forms G).call (evOn (x := (x.2, fun _ => True)) h.1.2 inferInstance (ev_pair inferInstance B))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem symbols_made : Made (2 ^ 12) fun c => ∀ E N (z : Cost.Held (Cost.both (upto 63) (Cost.both (short (2 * N)) (Cost.both (upto 128) (upto N))))), 1 ≤ z.a.1 →
    N ≤ 2 ^ 21 → z.a.2.2.2 = N → Ev E z.w (codeword z.a.1 z.a.2.1 z.a.2.2.1) (short N) c (N * 224400 + 2 ^ 25) := by
  apply Exists.intro; refine ⟨fun E N z e₀ e₁ e₂ => ?_, ?_⟩
  · have e (g : ℕ) : codeword z.a.1 z.a.2.1 z.a.2.2.1 g =
        ((List.range (z.a.1 + 1)).map fun k => (z.a.2.2.1 : Twin) ^ k * z.a.2.1 ((z.a.1 + 1) * g + k)).sum := by
      unfold codeword curve; rw [Finset.sum_apply]; rfl
    have h3 : Ev E z.w (fun k : ℕ => (z.a.2.2.1 : Twin) ^ k) (lower 65 twin) _ (2 ^ 25 - 100) := (ev_lower (N := 65) Ev.want fun _ _ => ev_into).le (by decide +kernel)
    have V : Has (Cost.both (upto 63) (Cost.both (table twin) any)) (z.a.1, z.a.2.1, ()) z.w := ⟨z.ok.1, z.ok.2.1.1.1, trivial⟩
    refine' (h3.keep fun u p => ev_short (m := 224200) (e₂ ▸ (inferInstance : Ev E _ z.a.2.2.2 (upto N) _ _)) (e₁.trans (by decide)) ?x ?y).le ?z
    case x =>
      intro g _
      rw [e]
      generalize hp : (fun k : ℕ => (z.a.2.2.1 : Twin) ^ k) = pw at p
      simp only [show ∀ k, (z.a.2.2.1 : Twin) ^ k = pw k from fun k => congrFun hp k]
      have : Has _ pw u := ⟨p⟩
      have : Has (upto (2 ^ 21)) g.a g.w := ⟨g.ok.1, g.ok.2.trans e₁⟩
      generalize g.a = i, g.w = o at *
      exact (ev_dotT (f := pw) (inferInstance : Ev E _ (List.range (z.a.1 + 1)) (many _ _) _ _) (by decide) fun y _ => ev_into).le (by decide +kernel)
    case y => intro g l; rw [e]; exact List.sum_eq_zero fun x q => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 q; rw [z.ok.2.1.2 _ (by nlinarith), mul_zero]
    case z => omega
  · exact Sized.out.trans (by decide +kernel)
theorem evSymbols {x : Vals} {o : ℕ} (N : ℕ) (h : Ev E v (n, x, o) (Cost.both (upto 63) (Cost.both (short (2 * N)) (upto 128))) c m) (e : 1 ≤ n)
    (e' : N ≤ 2 ^ 21 := by decide) : Ev E v (codeword n x o) (short N)
      (.comp symbols_made.code (.comp (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.num N)))) c)) (m + N * 224400 + 2 ^ 25 + 40) := by
  have : N.size ≤ 22 := Nat.size_le.2 (by omega)
  exact ((h.comp (e' := (n, x, o, N)) (m' := 36) fun u p => ⟨_, 1 + (3 + (3 + (N.size + 1) + 1) + 1) + 1, rfl, ⟨p.1, p.2.1, p.2.2, rfl, le_rfl⟩, by omega⟩).comp
    fun u p => symbols_made.spec E N ⟨_, u, p⟩ e e' rfl).le (by omega)
end MoulinMajority.Counted.Cheaters.Form
