import Quantum.Proof.BaseServe
import Rime.Proof.Core.Stock
import Rime.Proof.Core.Stock.Join
import Rime.Proof.Game.Face
import Rime.Proof.Shake.StockSpec
import Shared.Members.Stock
open Common Rime.Model
noncomputable section
namespace Rime.Shake.Stock
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Common.Hop (calls_add calls_each fixed_bind fixed_map)
open Shared.Games.Roster.Core.Stock (shake Secret expandA expandS expandMask app fromSeed attempt loop stream keyAt)
variable {α β : Type} {L n m : ℕ} {c : Hash → Bool}
def Good (c : Hash → Bool) (n : ℕ) (p : Code L α) : Prop := Drawless p ∧ Law.Calls c p n
theorem Good.pure (a : α) : Good (L := L) c n (Pure.pure a) := ⟨trivial, trivial⟩
theorem Good.bind {p : Code L α} {f : α → Code L β} (h : Good c n p) (h' : ∀ a, Good c m (f a)) : Good c (n + m) (p >>= f) :=
  ⟨Small.drawless_bind h.1 fun a => (h' a).1, calls_add h.2 fun a => (h' a).2⟩
theorem Good.each {k : ℕ} {f : Fin k → Code L α} (h : ∀ i, Good c n (f i)) : Good c (k * n) (Common.each k f) :=
  ⟨Small.drawless_each fun i => (h i).1, calls_each fun i => (h i).2⟩
theorem Good.map {p : Code L α} (f : α → β) (h : Good c n p) : Good c n (f <$> p) := h.bind (m := 0) fun _ => .pure _
theorem Good.mono {p : Code L α} (h : Good c n p) (l : n ≤ m) : Good c m p := ⟨h.1, Law.calls_mono h.2 l⟩
theorem Good.ask (z : Hash) (f : Ans L z → α) (h : (c z).toNat ≤ n) : Good c n (.ask z fun r => .ret (f r)) :=
  ⟨fun _ => trivial, h, fun _ => trivial⟩
def On (L : ℕ) (c : Hash → Bool) (n : ℕ) (p : Roster.Core.Stock.X α) : Prop := Good c n (p.via (onto L))
theorem On.pure (a : α) : On L c n (Pure.pure a) := Good.pure a
theorem On.bind {p : Roster.Core.Stock.X α} {f : α → Roster.Core.Stock.X β} (h : On L c n p) (h' : ∀ a, On L c m (f a)) :
    On L c (n + m) (p >>= f) := by rw [On, via_bind]; exact Good.bind h h'
theorem On.each {k : ℕ} {f : Fin k → Roster.Core.Stock.X α} (h : ∀ i, On L c n (f i)) : On L c (k * n) (Common.each k f) := by
  rw [On, via_each]; exact Good.each h
theorem on_hash (y : Bytes) (h : (c (.inr y)).toNat ≤ n) : On L c n (Roster.Core.Stock.hash y) := Good.ask _ _ h
theorem on_stream (y : Bytes) (h : (c (.inr y)).toNat ≤ n) : On L c (n + (n + 0)) (stream y) :=
  (on_hash y h).bind fun _ => On.bind (Good.ask (.inr y) _ h) fun _ => .pure _
theorem on_expandA (rho : Key) (h : ∀ y, (c (.inl y)).toNat ≤ n) : On L c (6 * (5 * n) + 8 * (7 * n)) (Roster.Core.Stock.expandA rho) := by
  refine On.bind ?_ fun A => .each fun i => .each fun j => ?_
  · rw [On, via_call]
    exact Good.each fun _ => Good.each fun _ => (Good.ask (.inl _) id (h _)).map _
  · split_ifs
    · exact .pure _
    · exact Good.ask (.inl _) _ (h _)
theorem on_expandS (seed : Bytes) (k r : ℕ) (h : ∀ i, (c (.inr (seed ++ Groups.le 2 i))).toNat ≤ n) :
    On L c (k * (n + (n + 0)) + 0) (expandS seed k r) := On.bind (.each fun _ => on_stream _ (h _)) fun _ => .pure _
abbrev any : Hash → Bool := fun _ => true
theorem on_front (xi : Key) : On L any 117 (front xi) :=
  (on_hash (n := 1) _ le_rfl).bind (m := 116) fun _ => (on_expandA (n := 1) _ fun _ => le_rfl).bind (m := 30) fun _ =>
    (on_expandS (n := 1) _ 7 0 fun _ => le_rfl).bind (m := 16) fun _ => (on_expandS (n := 1) _ 8 7 fun _ => le_rfl).bind (m := 0) fun _ => .pure _
theorem short_front (xi : Key) : On L long 0 (front xi) := by
  have s (o : Out) (i : ℕ) : (long (.inr ((take 96 o).drop 32 ++ Groups.le 2 i))).toNat ≤ 0 := by
    have : ((take 96 o).drop 32 ++ Groups.le 2 i).length = 66 := by
      simp only [take, Groups.le, List.length_append, List.length_drop, List.length_take, List.length_ofFn]; rfl
    simp only [long, this]; decide
  exact (on_hash (n := 0) _ (by simp [long])).bind (m := 0) fun o => (on_expandA (n := 0) _ fun _ => le_rfl).bind (m := 0) fun _ =>
    (on_expandS (n := 0) _ 7 0 (s o)).bind (m := 0) fun _ => (on_expandS (n := 0) _ 8 7 (s o)).bind (m := 0) fun _ => .pure _
theorem split : Split := fun xi => by
  simp only [fromSeed, front, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, map_eq_pure_bind]
theorem hedged : Hedged := fun sk ctx m h => by
  unfold Roster.Core.Stock.sign signWith
  simp only [if_pos h]
theorem on_attempt (sk A mu seed kappa) : On L any 16 (attempt sk A mu seed kappa) :=
  On.bind (n := 7 * (1 + (1 + 0)) + 0) (m := 2) (On.bind (.each fun _ => on_stream _ le_rfl) fun _ => .pure _) fun _ =>
    (on_hash (n := 1) _ le_rfl).bind (m := 1) fun _ => (on_hash (n := 1) _ le_rfl).bind (m := 0) fun _ => .pure _
theorem on_loop {step : ℕ → Roster.Core.Stock.X (Option Bytes)} (h : ∀ i, On L c n (step i)) : ∀ left i, On L c (n * left) (loop step left i)
  | 0, _ => .pure _
  | left + 1, i => by
    rw [mul_add, mul_one, add_comm (n * left)]
    refine (h i).bind fun r => ?_
    cases r with
    | none => exact on_loop h left (i + 1)
    | some y => exact .pure _
theorem on_signWith (sk ctx m rnd) : On L any 16088 (signWith sk ctx m rnd) := by
  unfold signWith
  split_ifs
  · exact (on_expandA (n := 1) _ fun _ => le_rfl).bind (m := 16002) fun _ => (on_hash (n := 1) _ le_rfl).bind (m := 16001) fun _ =>
      (on_hash (n := 1) _ le_rfl).bind (m := 16 * 1000) fun _ => on_loop (fun _ => on_attempt ..) 1000 0
  · exact .pure _
theorem on_lift {p : P α} (d : Drawless p) (h : p.Calls (fun _ => true) n) : On L any n (Roster.Core.Stock.lift p) := by
  induction p generalizing n with
  | ret a => exact .pure _
  | draw p k ih => exact d.elim
  | ask x k ih => exact ⟨fun r => (ih _ (d _) (h.2 _)).1, h.1, fun r => (ih _ (d _) (h.2 _)).2⟩
theorem on_verify (pk ctx m y) : On L any 90 (Roster.Core.Stock.verify pk ctx m y) := by
  unfold Roster.Core.Stock.verify
  split_ifs
  · refine (on_expandA (n := 1) _ fun _ => le_rfl).bind (m := 4) fun _ => on_lift ?_ (Roster.Stock.verify_calls ..).1
    unfold Groups.Stock.verify
    cases Standard.sigDecode Standards.Fips204.ML_DSA_87 y with
    | none => trivial
    | some _ => exact fun _ _ _ _ => trivial
  · exact .pure _
theorem on_sign (xi ctx m rnd) : On L any 16206 (fromSeed xi >>= fun k => signWith k.2 ctx m rnd) := by
  rw [split xi]
  exact On.bind (n := 117 + (1 + 0)) (m := 16088) ((on_front xi).bind fun _ => (on_hash (n := 1) _ le_rfl).bind (m := 0) fun _ => .pure _)
    fun _ => on_signWith ..
theorem key_eq (xi) : (scheme L).key xi = (fun k (i : Fin 2592) => k.1.getD i 0) <$> (front xi).via (onto L) := by simp only [scheme]
theorem sign_eq (xi ctx m rnd) : (scheme L).sign xi ctx m rnd =
    (·.1) <$> (fromSeed xi >>= fun k => signWith k.2 ctx m rnd).via (onto L) := by simp only [scheme]
theorem verify_eq (vk ctx m y) : (scheme L).verify vk ctx m y =
    (fun p : Prop => decide p) <$> (Roster.Core.Stock.verify (B.bytes vk) ctx m y).via (onto L) := by simp only [scheme]
theorem On.map {p : Roster.Core.Stock.X α} (f : α → β) (h : On L c n p) : Good c n (f <$> p.via (onto L)) := Good.map f h
theorem fits : Fits := fun L => by
  have a (xi) : Good any 16206 ((scheme L).key xi) := by rw [key_eq]; exact ((on_front xi).map _).mono (by decide)
  have b (xi c m rnd) : Good any 16206 ((scheme L).sign xi c m rnd) := by rw [sign_eq]; exact (on_sign xi c m rnd).map _
  have d (vk c m s) : Good any 16206 ((scheme L).verify vk c m s) := by
    rw [verify_eq]; exact ((on_verify (B.bytes vk) c m s).map _).mono (by decide)
  have f (xi) : Good long 0 ((scheme L).key xi) := by rw [key_eq]; exact (short_front xi).map _
  generalize scheme L = S at a b d f ⊢
  exact ⟨⟨fun _ => (a _).1, fun _ _ _ _ => (b ..).1, fun _ _ _ _ => (d ..).1⟩,
    ⟨fun _ => (a _).2, fun _ _ _ _ => (b ..).2, fun _ _ _ _ => (d ..).2⟩, fun xi => (f xi).2⟩
theorem long_enough : Long := fun ρ h W w => by
  have : ∀ ρ ∈ allowed, 540 ≤ 192 * bits ρ.t * (ρ.K + 4) := by decide +kernel
  have := this ρ h
  show 640 ≤ 100 + _ + _ + 192 * bits ρ.t * (ρ.K + 4)
  omega
theorem plain_onto (z) : Drawless (onto L z) := by
  rcases z with (_ | rho) | ⟨_, _⟩ | _
  · exact fun _ => trivial
  · exact Small.drawless_each fun _ => Small.drawless_each fun _ _ => trivial
  all_goals exact fun _ => trivial
theorem pure_inj {a b : α} (h : (PMF.pure a : PMF α) = .pure b) : a = b :=
  (PMF.mem_support_pure_iff b a).1 (by rw [← h]; exact (PMF.mem_support_pure_iff a a).2 rfl)
theorem bytes_pack (y : Bytes) (l : y.length = n) : B.bytes (fun i : Fin n => y.getD i 0) = y :=
  List.ext_getElem (by rw [B.bytes, List.length_ofFn, l]) fun i _ h => by
    simp only [B.bytes, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h
section
variable (t : Roster.Core.Stock.Table)
theorem front_key (xi : Key) {f : Bytes × Secret} (hf : fixed t (front xi) = .pure f) : (keyAt t xi).1 = f.1 := by
  have := Roster.Core.Stock.at_fromSeed t xi
  rw [split xi, fixed_bind, hf, PMF.pure_bind, fixed_map, Roster.Core.Stock.at_hash, PMF.pure_map] at this
  rw [← pure_inj this]
theorem key_length (xi : Key) : (keyAt t xi).1.length = 2592 := by
  obtain ⟨_, _, _, _, _, e⟩ := Roster.Core.Stock.key_form t xi
  rw [e]; exact Roster.Core.Stock.encode_length _
theorem in_sign {sk ctx m rnd r} (h : r ∈ (fixed t (signWith sk ctx m rnd)).support) (s : r.1.isSome) :
    r ∈ (fixed t (Roster.Core.Stock.sign sk ctx m)).support := by
  have c : ctx.length ≤ 255 := by
    by_contra c
    rw [signWith, if_neg c] at h
    rw [(PMF.mem_support_pure_iff ..).1 h] at s; cases s
  rw [hedged _ _ _ c, fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨rnd, ?_, h⟩
  rw [show fixed t (sample (unif Key)) = (unif Key).bind PMF.pure from rfl, PMF.bind_pure]
  exact PMF.mem_support_uniformOfFintype _
theorem verifies (xi : Key) {ctx m y j} (h : (some y, j) ∈ (fixed t (Roster.Core.Stock.sign (keyAt t xi).2 ctx m)).support) :
    fixed t (Roster.Core.Stock.verify (keyAt t xi).1 ctx m y) = .pure True := by
  have k : keyAt t xi ∈ (fixed t Roster.Core.Stock.ident.keygen).support := by
    rw [Roster.Core.Stock.at_keygen]
    exact (PMF.mem_support_map_iff (keyAt t) ..).2 ⟨xi, PMF.mem_support_uniformOfFintype _, rfl⟩
  have := Roster.Core.Stock.correct t (keyAt t xi) k ctx m y j
  dsimp only [Roster.Core.Stock.ident] at this
  exact (this h).1
end
end Rime.Shake.Stock
