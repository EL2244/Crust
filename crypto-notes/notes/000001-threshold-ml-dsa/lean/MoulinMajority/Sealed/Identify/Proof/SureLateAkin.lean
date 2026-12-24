import MoulinMajority.Sealed.Identify.Proof.SureLateBase
/-! # The steps of honest parties follow those of one signer -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
open Shared.Gauss MoulinMajority.Check
variable {g : Oracles} {u : Task G} {o : Party G → OutputShares} {L : Prop} {φ : β → γ} {i : Party G}
theorem fit_agrees {s : Finset (Party G)} {f : ℕ} {x y : Party G → Vals} (h : ∀ j ∈ s, x j = y j) : fit G.point s f x = fit G.point s f y :=
  congrArg (fun P : (ℕ → Vals) → Prop => if h : ∃ c, P c then some h.choose else none)
    (funext fun _ => propext (forall₂_congr fun j hj => by rw [h j hj]))
theorem Akin.map (ψ : β → γ) {p : PostCommit G β} {q : Party G → PostCommit G β} {due} (h : Akin g u i o L id p q due) :
    Akin g u i o L ψ p (fun j => ψ <$> q j) due := by
  induction p generalizing q due with
  | ask x k ih => exact ih _ h
  | fail => trivial
  | done b => exact fun j hj => by rw [run_map_late, h j hj]; rfl
  | send s k ih =>
    obtain ⟨h0, h1, s', k', h2, h3⟩ := h
    exact ⟨h0, h1, s', fun j r l => ψ <$> k' j r l, fun j hj => ⟨by rw [run_map_late, (h2 j hj).1]; rfl, (h2 j hj).2⟩, fun b hb =>
      ⟨(h3 b hb).1, (h3 b hb).2.1, fun f e e' r l r' l' a => ih _ _ ((h3 b hb).2.2 f e e' r l r' l' a)⟩⟩
theorem Akin.congr {p : PostCommit G β} {q q' : Party G → PostCommit G γ} {due} (h : Akin g u i o L φ p q due)
    (e : ∀ j ∈ u.parties \ G.corrupt, (q' j).run g = (q j).run g) : Akin g u i o L φ p q' due := by
  induction p with
  | ask y k ih => exact ih _ h
  | fail => trivial
  | done b => exact fun j hj => (e j hj).trans (h j hj)
  | send s k _ =>
    obtain ⟨h0, h1, s', k', h2, h3⟩ := h
    exact ⟨h0, h1, s', k', fun j hj => ⟨(e j hj).trans (h2 j hj).1, (h2 j hj).2⟩, h3⟩
theorem Akin.ask {x : Ask} {k : x.Ans → PostCommit G β} {k' : Party G → x.Ans → PostCommit G γ} {due}
    (h : Akin g u i o L φ (k (x.at g)) (fun j => k' j (x.at g)) due) : Akin g u i o L φ (.ask x k) (fun j => .ask x (k' j)) due :=
  Akin.congr (p := k (x.at g)) h fun _ _ => rfl
theorem Akin.require {p : Prop} {k : Unit → PostCommit G β} {k' : Party G → Unit → PostCommit G γ} {due}
    (h : Akin g u i o L φ (k ()) (k' · ()) due) : Akin g u i o L φ (MoulinMajority.require p >>= k) (fun j => MoulinMajority.require p >>= k' j) due := by
  simp only [st_require_bind]
  split_ifs
  · exact h
  · trivial
variable (hG : G.Ok) (ok : u.Ok) (hi : i ∈ u.parties)
include ok hi in
theorem akin_list {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step due} {k : (ℕ → Vals) → PostCommit G β} {k' : Party G → (ℕ → Vals) → PostCommit G γ}
    (hx : L → ∃ A, ∀ j ∈ u.parties \ G.corrupt, x j (o j) = curve u.f A (G.point j))
    (hd : ∀ j ∈ u.parties \ G.corrupt, ∀ d ∈ due, x j (o j) = codeword u.f d (G.point j)) (h : ∀ c, Akin g u i o L φ (k c) (k' · c) none) :
    Akin g u i o L φ (.send (listFlight u i x₀ step) fun _ l => (fit G.point u.parties u.f l).elim .fail k)
      (fun j => .send (listFlight u j (x j) step) fun _ l => (fit G.point u.parties u.f l).elim .fail (k' j)) due := by
  have li : (listFlight u i x₀ step).lists = true := decide_eq_true hi
  refine ⟨.inr rfl, nofun, _, _, fun j hj => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, (decide_eq_true (mem_sdiff.1 hj).1).trans li.symm, fun n => absurd li n⟩, fun b hb => ?_⟩
  have e (j) (hj : j ∈ u.parties \ G.corrupt) : shownAt (listFlight u i x₀ step) b j = x j (o j) := by
    simp [shownAt, listFlight, ok.2.1.ne_empty, (hb j hj).2, (mem_sdiff.1 hj).1]
  refine ⟨fun j hj d hd' => (e j hj).trans (hd j hj d hd'), fun l _ => fit_isSome.2 ((hx l).imp fun A hA j hj => (e j hj).trans (hA j hj)),
    fun f _ _ r l r' l' a => ?_⟩
  obtain ⟨a, a'⟩ := a li
  have same (j) (hj : j ∈ u.parties \ G.corrupt) : fit G.point u.parties u.f (l' j) = fit G.point u.parties u.f l :=
    fit_agrees fun e he => (a' j hj e he).trans (a e he).symm
  refine Akin.congr (q := fun j => (fit G.point u.parties u.f l).elim .fail (k' j)) ?_ fun j hj => by rw [same j hj]
  show Akin g u i o L φ ((fit G.point u.parties u.f l).elim .fail k) _ none
  cases fit G.point u.parties u.f l
  · trivial
  · exact h _
include ok hi in
theorem akin_opened {x step} {k : Vals → PostCommit G β} {k' : Party G → Vals → PostCommit G γ} (hx : L → OnLine u o x)
    (h : ∀ v, Akin g u i o L φ (k v) (k' · v) none) :
    Akin g u i o L φ (openChecked u i x step >>= k) (fun j => openChecked u j x step >>= k' j) none := by
  simp only [opened_bind]
  exact akin_list ok hi hx nofun fun c => h (c 0)
theorem cut_twice (n : ℕ × ℕ) (y : Vals) : cut n (cut n y) = cut n y := by
  funext k; ext <;> simp only [cut] <;> split_ifs <;> rfl
include hG ok hi in
theorem akin_spread {n x step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} (hx : L → OnLine u o x)
    (h : ∀ v, Akin g u i o L φ (k v) (k' · v) none) :
    Akin g u i o L φ (openBatched u i n x 0 step >>= k) (fun j => openBatched u j n x 0 step >>= k' j) none := by
  simp only [spread_bind]
  refine ⟨.inr rfl, fun _ => rfl, _, _, fun j _ => ⟨rfl, ⟨rfl, rfl, fun i hi => if_pos hi⟩, rfl, fun n => absurd rfl n⟩, fun b hb => ?_⟩
  have e₀ (j) (hj : j ∈ u.parties \ G.corrupt) : shownAt (spreadFlight u n x step) b j = cut n (x (o j)) := by rw [shownAt, if_pos (.inl rfl), (hb j hj).1]; rfl
  refine ⟨nofun, fun l _ => ?_, fun F hF _ r l r' l' a => ?_⟩
  · obtain ⟨A, hA⟩ := hx l
    exact fit_isSome.2 ⟨fun m => cut n (A m), fun j hj => (e₀ j hj).trans ((congrArg (cut n) (hA j hj)).trans (map_curve (cutL n) ..))⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have inj : Set.InjOn G.point u.parties := (point_injOn hG _).mono (coe_subset.2 ok.1)
  have top (a) (_ : a ∈ u.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many : u.f + 1 ≤ #(u.parties \ G.corrupt) := by
    have := card_sdiff_add_card_inter u.parties G.corrupt
    have := corrupt_le hG ok
    have := (f_bounds hG ok).2
    omega
  have e (j) (hj : j ∈ u.parties \ G.corrupt) : shownAt (spreadFlight u n x step) b j = curve u.f (fun m => cut n (F m)) (G.point j) := by
    rw [e₀ j hj, ← cut_twice, ← e₀ j hj, fit_spec hF j (mem_sdiff.1 hj).1]; exact map_curve (cutL n) ..
  have F0 : F 0 = cut n (F 0) := fit_agree inj top hF sdiff_subset many e 0 (Nat.zero_le _)
  have own (j : Party G) : ∃ c, fit G.point u.parties u.f (fun i => codeword u.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword u.f (F 0) (G.point j) := by
    have at' (i) (hi : i ∈ u.parties) : codeword u.f (b i).toCoordinator (G.point j) =
        curve u.f (fun m => codeword u.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword u.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve at'
    exact ⟨c, hc, fit_unique inj top (many.trans (card_le_card sdiff_subset)) hc at' 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  obtain ⟨a, a'⟩ := a rfl
  have fi : fit G.point u.parties u.f l = some (c i) := (fit_agrees a).trans (hc i)
  have fj (j) (hj : j ∈ u.parties \ G.corrupt) : fit G.point u.parties u.f (l' j) = some (c j) := (fit_agrees (a' j hj)).trans (hc j)
  have sh (j) : cat (ceilDiv n.1 (u.f + 1), ceilDiv n.2 (u.f + 1)) (c j 0) 0 = codeword u.f (F 0) (G.point j) := by rw [c0, F0, symbols_short]
  dsimp only
  rw [fi]
  refine Akin.congr (akin_list (x := fun j _ => cat (ceilDiv n.1 (u.f + 1), ceilDiv n.2 (u.f + 1)) (c j 0) 0) ok hi
    (fun _ => ⟨_, fun j _ => (sh j).trans (symbols_eq ..)⟩) (fun j _ d hd => by cases hd; exact sh j) fun c => h _) fun j hj => by rw [fj j hj]; rfl
theorem akin_told {x : OutputShares → Vals} (hx : L → OnLine u o x) : Akin g u i o L φ (.send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail)
    (fun _ => .send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail) none := by
  refine ⟨.inl rfl, nofun, _, _, fun j _ => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, fun _ => rfl⟩, fun b hb => ⟨nofun, fun l _ => ?_, fun _ _ h => absurd rfl h⟩⟩
  exact fit_isSome.2 ((hx l).imp fun A hA j hj => by rw [← hA j hj, shownAt, if_pos (.inr rfl), (hb j hj).1])
include hG ok hi in
theorem akin_load (key word told) : Akin g u i o (Lined u o) some (openMaskedKey u i key word told) (fun j => some <$> openMaskedKey u j key word told) none :=
  Akin.map _ (akin_spread hG ok hi (fun ho => ho.onLine ((Lin.name .key).sub (.name .keyMask)) fun o => by simp) fun _ => Akin.ask fun _ _ => rfl)
theorem akin_signEnd (c live acc) : Akin g u i o (Lined u o) id (signEnd (G := G) c live acc) (fun _ => signEnd c live acc) none :=
  Akin.require (akin_told fun ho => ho.onLine (lin_signZs c _) fun o => by unfold signZ; simp)
include ok hi
theorem akin_signAcc (c live v) : Akin g u i o (Lined u o) id (signAcc u i c live v) (fun j => signAcc u j c live v) none :=
  akin_opened ok hi (fun ho => ho.onLine (lin_accPoints u live _) fun o => by simp [accPoints]) (akin_signEnd c live)
theorem akin_signGv (p ts mu z) : Akin g u i o (Lined u o) id (signGv u i p ts mu z) (fun j => signGv u j p ts mu z) none := by
  have go (c : ℕ → Option Chal) (live : List ℕ) : Akin g u i o (Lined u o) id
      (require (live ≠ []) >>= fun _ => openChecked u i (gvPoints u p.maskedKey c live) (.testValue c) >>= signAcc u i c live)
      (fun j => require (live ≠ []) >>= fun _ => openChecked u j (gvPoints u p.maskedKey c live) (.testValue c) >>= signAcc u j c live) none :=
    Akin.require (akin_opened ok hi (fun ho => ho.onLine (lin_gvPoints u p.maskedKey _ _) fun o => by simp only [gvPoints, gvPoint_pad]) (akin_signAcc ok hi _ _))
  have e (j : Party G) : signGv u j p ts mu z = .ask (.offsets u.row p.A mu (tildes p ts z.1)) fun pick =>
      let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      require (live ≠ []) >>= fun _ => openChecked u j (gvPoints u p.maskedKey c live) (.testValue c) >>= signAcc u j c live := rfl
  simp only [e]
  exact Akin.ask (go _ _)
include hG in
theorem akin_sign (p : ReadyBatch) (ts msg) :
    Akin g u i o (Lined u o) (fun _ => (none : Option ReadyBatch)) (signing u i p ts msg) (fun j => (fun _ => none) <$> signing u j p ts msg) none := by
  refine Akin.map _ ?_
  simp only [signing_eq]
  refine Akin.ask ⟨.inr rfl, nofun, _, _, fun j _ => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, fun _ => rfl⟩, fun b hb =>
    ⟨nofun, fun _ h => absurd h (by simp [ok.2.1.ne_empty]), fun f _ _ _ _ _ _ _ => ?_⟩⟩
  exact akin_spread hG ok hi (fun ho => ho.onLine (lin_signW p.A ts) fun o => by simp [signW]) (akin_signGv ok hi p ts _)
end MoulinMajority.Sealed.Identify.Sure
