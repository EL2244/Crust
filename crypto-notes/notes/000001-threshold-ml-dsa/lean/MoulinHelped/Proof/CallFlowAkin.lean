import MoulinHelped.Proof.CallSteps
open Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {t : Task G} {o : Party G → OutputShares} {β γ : Type} {φ : β → γ} {i : Party G} {n : ℕ × ℕ} {e : ℕ}

theorem Akin.map (ψ : β → γ) {p : PostCommit G β} {q : Party G → PostCommit G β} {due} (h : Akin t g i o n id p q due e) :
    Akin t g i o n ψ p (fun j => ψ <$> q j) due e := by
  induction p generalizing q due e with
  | ask x k ih => exact ih _ h
  | fail => trivial
  | done b => exact fun j hj => by rw [run_map_late, h j hj]; rfl
  | send s k ih =>
    obtain ⟨a1, a2, a3, a4, a5, s', k', h2, h3⟩ := h
    exact ⟨a1, a2, a3, a4, a5, s', fun j r l => ψ <$> k' j r l, fun j hj => ⟨by rw [run_map_late, (h2 j hj).1]; rfl, (h2 j hj).2⟩,
      fun b hb => ⟨(h3 b hb).1, (h3 b hb).2.1, fun f r u u' => ih _ _ ((h3 b hb).2.2 f r u u')⟩⟩
theorem Akin.ask {x : Ask} {k : x.Ans → PostCommit G β} {k' : Party G → x.Ans → PostCommit G γ} {due}
    (h : Akin t g i o n φ (k (x.at g)) (fun j => k' j (x.at g)) due e) :
    Akin t g i o n φ (.ask x k) (fun j => .ask x (k' j)) due e := by
  change Akin t g i o n φ (k (x.at g)) _ due e
  generalize k (x.at g) = p at h ⊢
  induction p with
  | ask y k ih => exact ih _ h
  | _ => exact h
theorem Akin.require {p : Prop} {k : Unit → PostCommit G β} {k' : Party G → Unit → PostCommit G γ} {due}
    (h : Akin t g i o n φ (k ()) (k' · ()) due e) : Akin t g i o n φ (MoulinHelped.require p >>= k) (fun j => MoulinHelped.require p >>= k' j) due e := by
  simp only [st_require_bind]
  split_ifs
  · exact h
  · trivial
variable (hG : G.Ok) (ok : t.Ok) (hi : i ∈ t.parties)
include ok hi in
theorem akin_list {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step due} {k : (ℕ → Vals) → PostCommit G β} {k' : Party G → (ℕ → Vals) → PostCommit G γ}
    (he : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 18) (hs : ∀ y, step = .testValue y → e = 3)
    (hx : ∃ A, ∀ j ∈ t.parties \ G.corrupt, x j (o j) = curve t.f A (G.point j))
    (hd : ∀ j ∈ t.parties \ G.corrupt, ∀ d ∈ due, x j (o j) = codeword t.f d (G.point j)) (h : ∀ c, Akin t g i o n φ (k c) (k' · c) none (e + 1)) :
    Akin t g i o n φ (.send (listFlight t i x₀ step) fun _ l => (fit G.point t.parties t.f l).elim .fail k)
      (fun j => .send (listFlight t j (x j) step) fun _ l => (fit G.point t.parties t.f l).elim .fail (k' j)) due e := by
  refine ⟨by omega, ⟨fun u => absurd u ok.2.1.ne_empty, by omega⟩, ⟨nofun, by omega⟩, fun _ => decide_eq_true hi, hs, _, _,
    fun j _ => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, nofun⟩, fun b hb => ?_⟩
  have u (j) (hj : j ∈ t.parties \ G.corrupt) : shownAt (listFlight t i x₀ step) b j = x j (o j) := by
    simp [shownAt, listFlight, ok.2.1.ne_empty, hb j hj, (mem_sdiff.1 hj).1]
  refine ⟨fun j hj d hd' => (u j hj).trans (hd j hj d hd'), fun _ => fit_isSome.2 (hx.imp fun A hA j hj => (u j hj).trans (hA j hj)),
    fun f r _ _ => ?_⟩
  simp only [listFlight, Bool.false_eq_true, if_false]
  cases fit G.point t.parties t.f fun i => if i ∈ t.parties then (b i).entry i else 0
  · trivial
  · exact h _
include ok hi in
theorem akin_opened {x step} {k : Vals → PostCommit G β} {k' : Party G → Vals → PostCommit G γ} (he : e = 3 ∨ e = 4) (hs : ∀ y, step = .testValue y → e = 3)
    (hx : OnLine t o x) (h : ∀ v, Akin t g i o n φ (k v) (k' · v) none (e + 1)) :
    Akin t g i o n φ (openChecked t i x step >>= k) (fun j => openChecked t j x step >>= k' j) none e := by
  simp only [opened_bind]
  exact akin_list ok hi (by omega) hs hx nofun fun c => h (c 0)
theorem cut_twice (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by
  funext k; simp only [cut]; split_ifs <;> rfl
include hG ok hi in
theorem akin_spread (hn : t.receivers = ∅) {x step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} (he : e = 1 ∨ e = 17)
    (hs : ∀ y, step ≠ .testValue y) (hx : OnLine t o x) (h : ∀ v, Akin t g i o n φ (k v) (k' · v) none (e + 2)) :
    Akin t g i o n φ (openBatched t i n x 0 step >>= k) (fun j => openBatched t j n x 0 step >>= k' j) none e := by
  simp only [spread_bind]
  obtain ⟨A, hA⟩ := hx
  refine ⟨by omega, ⟨fun u => absurd u ok.2.1.ne_empty, by omega⟩, ⟨fun _ => he, fun _ => rfl⟩, fun _ => rfl, fun y u => absurd u (hs y),
    _, _, fun j _ => ⟨rfl, ⟨rfl, rfl, fun i hi => if_pos hi⟩, rfl, fun _ => cut_twice ..⟩, fun b hb => ?_⟩
  have u (j) (hj : j ∈ t.parties \ G.corrupt) : shownAt (spreadFlight t n x step) b j = curve t.f (fun m => cut n (A m)) (G.point j) := by
    rw [shownAt, if_pos (.inl rfl), hb j hj]
    exact (congrArg (cut n) (hA j hj)).trans (map_curve (cutL n) ..)
  refine ⟨nofun, fun _ => fit_isSome.2 ⟨_, u⟩, fun F r hF _ => ?_⟩
  rw [tested, if_pos (.inl rfl)] at hF
  have inj : Set.InjOn G.point t.parties := (point_injOn hG _).mono (coe_subset.2 ok.1)
  have top (a) (_ : a ∈ t.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
    have := card_sdiff_add_card_inter t.parties G.corrupt
    have := corrupt_le hG ok
    have := (f_bounds hG ok hn).2
    omega
  have F0 : F 0 = cut n (A 0) := fit_agree inj top hF sdiff_subset many u 0 (Nat.zero_le _)
  have own (j : Party G) : ∃ c, fit G.point t.parties t.f (fun i => codeword t.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword t.f (F 0) (G.point j) := by
    have on (i) (hi : i ∈ t.parties) : codeword t.f (b i).toCoordinator (G.point j) =
        curve t.f (fun m => codeword t.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword t.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve on
    exact ⟨c, hc, fit_unique inj top (many.trans (card_le_card sdiff_subset)) hc on 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  simp only [spreadFlight, if_true, hc, Option.elim, c0, F0, symbols_short]
  exact akin_list ok hi (by omega) nofun ⟨_, fun j _ => symbols_eq ..⟩ (fun j _ d hd => by cases hd; rfl) fun c => h _

theorem akin_told {x : OutputShares → Vals} (hx : OnLine t o x) :
    Akin t g i o n φ (.send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail)
      (fun _ => .send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail) none 5 := by
  refine ⟨by omega, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨nofun, by omega⟩, by omega, nofun, _, _,
    fun j _ => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, nofun⟩, fun b hb => ⟨nofun, fun _ => ?_, fun _ _ _ h => absurd rfl h⟩⟩
  exact fit_isSome.2 (hx.imp fun A hA j hj => by rw [← hA j hj, shownAt, if_pos (.inr rfl), hb j hj])

variable (ho : Lined t fun j => Function.update (o j) .part 0)
include ho
include hG ok hi in
theorem akin_load (hn : t.receivers = ∅) (key word told) :
    Akin t g i o (2816, 0) some (openMaskedKey t i key word told) (fun j => some <$> openMaskedKey t j key word told) none 17 :=
  Akin.map _ (akin_spread hG ok hi hn (.inr rfl) nofun (ho.onLine_part ((Lin.name .key).sub (.name .keyMask)) (fun o => by simp) fun o => by simp)
    fun _ => Akin.ask fun _ _ => rfl)
theorem akin_signEnd (c live acc) : Akin t g i o n id (signEnd (G := G) c live acc) (fun _ => signEnd c live acc) none 5 :=
  Akin.require (akin_told (ho.onLine_part (lin_signZs c _) (fun o => by unfold signZ; simp) fun o => by unfold signZ; simp))
include ok hi
theorem akin_signAcc (c live v) : Akin t g i o n id (signAcc t i c live v) (fun j => signAcc t j c live v) none 4 :=
  akin_opened ok hi (.inr rfl) nofun (ho.onLine_part (lin_accPoints t live _) (fun o => by simp [accPoints]) fun o => by simp [accPoints]) (akin_signEnd ho c live)
theorem akin_signGv (p ts mu z) : Akin t g i o n id (signGv t i p ts mu z) (fun j => signGv t j p ts mu z) none 3 := by
  have go (c : ℕ → Option Chal) (live : List ℕ) : Akin t g i o n id
      (require (live ≠ []) >>= fun _ => openChecked t i (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t i c live)
      (fun j => require (live ≠ []) >>= fun _ => openChecked t j (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t j c live) none 3 :=
    Akin.require (akin_opened ok hi (.inl rfl) (fun _ _ => rfl)
      (ho.onLine_part (lin_gvPoints t p.maskedKey _ _) (fun o => by simp only [gvPoints, gvPoint_pad]) fun o => by simp only [gvPoints, gvPoint_part]) (akin_signAcc ok hi ho _ _))
  have u (j : Party G) : signGv t j p ts mu z = .ask (.offsets t.row p.A mu (tildes p ts z.1)) fun pick =>
      let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      require (live ≠ []) >>= fun _ => openChecked t j (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t j c live := rfl
  simp only [u]
  exact Akin.ask (go _ _)
include hG in
theorem akin_sign (hn : t.receivers = ∅) (p : ReadyBatch) (ts msg) : Akin t g i o (0, 1536 * ts.length) (fun _ => (none : Option ReadyBatch)) (signing t i p ts msg)
    (fun j => (fun _ => none) <$> signing t j p ts msg) none 0 := by
  refine Akin.map _ ?_
  simp only [signing_eq]
  refine Akin.ask ⟨by omega, ⟨fun u => absurd u ok.2.1.ne_empty, by omega⟩, ⟨nofun, by omega⟩, by omega, nofun, _, _,
    fun j _ => ⟨rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, nofun⟩, fun b hb =>
    ⟨nofun, fun h => absurd h (by simp [ok.2.1.ne_empty]), fun f r _ _ => ?_⟩⟩
  exact akin_spread hG ok hi hn (.inl rfl) nofun (ho.onLine_part (lin_signW p.A ts) (fun o => by simp [signW]) fun o => by simp [signW]) (akin_signGv ok hi ho p ts _)
omit ok hi ho in
theorem akins : Akins := fun _ _ _ _ _ hG ok hn hi ho => ⟨akin_load hG ok hi ho hn, akin_sign hG ok hi ho hn⟩
end MoulinHelped.ByteBlame.Road
