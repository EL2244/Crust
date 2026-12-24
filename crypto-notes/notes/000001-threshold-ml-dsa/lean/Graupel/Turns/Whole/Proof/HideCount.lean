import Graupel.Proof.LastMessage.SignLock
import Graupel.Proof.SignTopCount
import Graupel.Turns.Whole.Proof.Credit
/-! # Graupel with tokens: the search for an unlock string, priced by the attempts under the cap -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Function Common Common.Hop
open Graupel.Proof.Hops (tools)
open Graupel.Proof.Signer.W.Up.Hide (keyed_apart)

section Counts
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_or {o o' : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (h' : Law.Calls o' p b) :
    Law.Calls (fun x => o x || o' x) p (a + b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask x k ih =>
    have e := h.1; have e' := h'.1
    have u : (o x || o' x).toNat ≤ (o x).toNat + (o' x).toNat ∧ (o x).toNat ≤ (o x || o' x).toNat ∧
        (o' x).toNat ≤ (o x || o' x).toNat ∧ (o x || o' x).toNat ≤ 1 := by cases o x <;> cases o' x <;> simp
    refine ⟨show (o x || o' x).toNat ≤ a + b by omega, fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) ?_⟩
    cases k : o x <;> simp only [k, Bool.false_or, Bool.true_or, Bool.toNat_false, Bool.toNat_true] at * <;> omega
/-- A layer that makes at most one marked call below for a marked call, and none in any other step. -/
theorem calls_run (L : Layer I R α I' R' α') {mark : Q → Bool} {c : Q' → Bool}
    (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0) (step : ∀ x s, Law.Calls (onBelow c) (L.host x s) (mark x).toNat)
    (last : ∀ a s, Law.Calls (onBelow c) (L.last a s) 0) {B : I → Prog Q R α} {n : ℕ} (h : ∀ i, Law.Calls mark (B i) n) (i) :
    Law.Calls c (L.run B i) n := by
  have mine (p : Prog Q R α) : ∀ s k, Law.Calls mark p k → L.Mine (fun _ => false) (onBelow c) p s k := by
    induction p with
    | ret a => exact fun s k _ => Law.calls_mono (last a s) (Nat.zero_le _)
    | draw q f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      exact fun s k u => (if_neg nofun).mpr
        (Law.spends_of_calls (step x s) u.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (u.2 _) l))
  have := Pass.sends_layer (L := L) (o := fun _ => false) (o' := fun y => !c y) (c := id) (A := B) (m := n) (fun _ _ => nofun)
    (by
      simp only [Bool.not_not]
      exact fun i => Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l => mine _ _ _ (Law.calls_mono (h _) l)) i
  simpa only [Bool.not_not] using this
end Counts

/-- Marks the calls of the oracle on seeds. -/
def isCell {S : Hide.Setup} : Hide.Call S → Bool | .ora (.inr _) => true | _ => false
/-- Hidden seeds, for a caller with n calls of the oracle on seeds and m seeds shown. Its other calls are free. -/
theorem hide_counted (S : Hide.Setup) (B : Hop.Caller (Hide.Call.Reply S)) {n m : ℕ} (hn : Law.Calls isCell (B ()) n)
    (hm : Law.Calls Hide.Call.releases (B ()) m) : (Hide.real S).chance B ≤ (Hide.ideal S).chance B + (n + m) * eSeed := by
  have := Fintype.ofFinite S.Name
  have calls := calls_run (Hide.layer S) (c := Hide.isAsk) (fun _ _ _ => trivial) (fun x s => ?_) (fun _ _ => trivial)
    fun _ => calls_or hn hm
  · have near := keyed_apart (fun _ => unif S.Stream) (fun _ _ _ a b => a.trans b.symm) ((Hide.layer S).run B) _
      (by convert (Pass.meets _ _ _ _ _).1 _ _ calls using 2 with x; cases x <;> rfl)
    rw [Hide.early tools, Hide.late tools, Hide.card_seed] at near
    have := chains.2.2.2 _ _ _ _ (chance_nonneg ..) near
    simp only [Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_zero, Nat.cast_add] at this
    rwa [Real.sq_sqrt (add_nonneg (chance_nonneg ..) (by positivity))] at this
  rcases x with (z | z) | ⟨a, b⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  show Law.Calls _ ((Hide.asking S (.send a b) s).via _) (false || b).toNat
  simp only [Hide.asking]
  split
  · trivial
  cases b
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩

/-- Marks the oracle for masks, and the calls of marked oracles. -/
def isHide : Inner → Bool | .inl (.hide ..) => true | _ => false
def onOra {Z β : Type} (m : Z → Bool) : Sign.Call Z β → Bool | .ora z => m z | _ => false
/-- Marks the replies that grant an opening. -/
def granted {Z β ρ : Type} {V : Z → Type} : (x : Sign.Call Z β) → x.Reply V ρ → Bool
  | .use (.moment _), r => r.isSome
  | _, _ => false
/-- The caller asks for one mask at most for each opening that was granted. -/
def Paid (B : Given → Prog (Sign.Call Inner (Fin 8)) InReply Output) : Prop :=
  ∀ i, Pays (onOra isHide) granted (B i) 0 fun _ _ => True
/-- An opening that is granted uses one of the attempts under the cap. -/
theorem serve_used {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (c : Code R V β γ ρ σ) (C : Caps) (pk x s) :
    Leaves (fun r => (granted x r.1).toNat + (C.tries - r.2.1.used.length) ≤ C.tries - s.1.used.length) (c.serve C pk x s) := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | x
  · exact leaves_map _ fun _ => (zero_add _).le
  · exact leaves_map _ fun r => by cases r <;> exact (zero_add _).le
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ _ _ _ (not_exists.1 h)]; exact (zero_add _).le
    obtain ⟨b, h⟩ := h
    have l : 1 + (C.tries - (t.used.length + 1)) ≤ C.tries - t.used.length := by have := h.2.2.2; omega
    cases m : x.m with
    | none => rw [serve_split _ _ _ _ h m]; exact leaves_map _ fun _ => l
    | some m' =>
      rw [serve_opens _ _ _ _ h m]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => l
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    · obtain ⟨n, a, z, h⟩ := h; rw [serve_lock _ _ _ _ h]; exact leaves_map _ fun _ => (zero_add _).le
    · rw [serve_locked _ _ _ _ fun n a z e => h ⟨n, a, z, e⟩]; exact (zero_add _).le
variable (C : Caps) (E : Two.Sign.Engine)
open Boxed
/-- The route to the box on seeds, with no call for a mask. -/
def upQuiet : (z : Inner) → Prog _ HideReply z.Ans | .inl (.hide ..) => pure 0 | z => upHide z
theorem quiet_calls (z) : Law.Calls (onBelow isCell) (upQuiet z) 0 := by
  rcases z with (_ | _) | _
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem sending_hash (k s y) : Law.Calls (onBelow isCell) ((sending C E k).hash s y) 0 := calls_read s quiet_calls y
theorem sending_cells (x s) :
    Law.Calls (onBelow isCell) (hosting C (sending C E) (·.pk) x s) (onOra isHide x).toNat := by
  refine Law.calls_map.2 ?_
  rcases x with ((y | _) | _) | x | u
  · exact Law.calls_map.2 (calls_read s.2.2 quiet_calls y)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (calls_fresh ..)
  · exact use_calls (d := 0) (a := 0) (sending_hash C E _) (fun _ _ _ _ => trivial) (fun x mu b set _ _ =>
      calls_add (n := 0) (m := 0) (calls_arm set quiet_calls ..) fun _ => calls_written set quiet_calls _ x mu b _ _)
      (fun _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) le_rfl ..
theorem sending_pays (x s) : Pays (onBelow isCell) (fromBelow fun _ _ => false) (hosting C (sending C E) (·.pk) x s)
    ((onOra isHide x).toNat + (C.tries - s.2.1.used.length)) fun r m =>
      (granted x r.1).toNat + (C.tries - r.2.2.1.used.length) ≤ m :=
  pays_of (sending_cells C E x s) (Hops.Keygen.leaves_fmap (serve_used _ C _ x s.2)) (Nat.le_add_right ..) fun _ _ l u =>
    le_trans l (by omega)
theorem unsent (z) : Law.Calls (onBelow (!Hide.Call.isOra ·)) (upHide z) 0 := by
  rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
variable {B : Given → Prog (Sign.Call Inner (Fin 8)) InReply Output} (h : Paid B)
include h
open Two.Sign.Blind Two.Sign.Blind.Boxed in
/-- The masked z of an attempt that is shut becomes uniform, for a last step that reads no list. -/
theorem blind_hidden : (tried C E .ideal).chance B ≤ (tried C E .hidden).chance B + (C.tries + C.tries) * eSeed := by
  have sends : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    layer_own (code := sending C E) (w := 1) (fun _ s y => calls_read s unsent y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens unsent) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  have sent := (Pass.passes _ _ _ _ _ _ _ _ (layer C E (sending C E)) _ Hide.Call.isOra _
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl))).2.1
  have := hide_counted seeds _ (pays_run (layer C E (sending C E)) (fun s => C.tries - s.2.1.used.length) (c := C.tries)
    (fun _ _ _ => le_rfl) (sending_pays C E) (fun o s => calls_forges (d := 0) (sending_hash C E _) ..) h ()).calls
    (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq _ tools, seeds_eq _ tools, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  rw [tried_eq, tried_eq]
  exact this
open Two.Sign Two.Sign.Boxed in
/-- The same for the last step that reads the list. -/
theorem listed_hidden : (tried C E .ideal).chance B ≤ (tried C E .hidden).chance B + (C.tries + C.tries) * eSeed := by
  have sends : (layer C E (sending C E)).Own Sign.Call.isOra (onBelow (!Hide.Call.isOra ·)) B C.tries :=
    layer_own (code := sending C E) (w := 1) (fun _ s y => calls_read s unsent y) (fun _ x n s => calls_fresh s x n)
      (fun _ _ _ _ _ => trivial) (calls_opens unsent) (fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩) (by omega) B
  have sent := (Pass.passes _ _ _ _ _ _ _ _ (layer C E (sending C E)) _ Hide.Call.isOra _
    (layer_profile (up := upHide) (fun _ => rfl) (by rintro ((_ | _) | _) _ <;> exact weigh_below rfl le_rfl))).2.1
  have := hide_counted seeds _ (pays_run (layer C E (sending C E)) (fun s => C.tries - s.2.1.used.length) (c := C.tries)
    (fun _ _ _ => le_rfl) (sending_pays C E) (fun o s => calls_forges (d := 0) (sending_hash C E _) ..) h ()).calls
    (Hide.sent _ _ _ (sent B _ sends))
  rw [Hide.real, Hide.ideal, seeds_eq _ tools, seeds_eq _ tools, closes_congr fun g _ => shown_real g,
    closes_congr fun g _ => shown_ideal g] at this
  rw [tried_eq, tried_eq]
  exact this
end Graupel.Proof.Sign.Tokens
