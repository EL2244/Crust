import MoulinMajority.Witness.Bytes.RunBegin
import MoulinMajority.Witness.Bytes.RunBegun
import MoulinMajority.Witness.Bytes.RunFirst
import MoulinMajority.Witness.Bytes.RunKeyLateHost
import MoulinMajority.Witness.Bytes.RunKeysMoves
import MoulinMajority.Witness.Bytes.RunMeet
import MoulinMajority.Witness.Bytes.Spec
open Common.Hop MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open MoulinMajority.Approvals (hashOf)

def wkS (i : Fin 3) : Sit := ⟨i.val, by have := i.2; simp [ByteMove.Run.Tri, Witness.trio]⟩
def wkPre (y : Bytes) (pk : Sit → Bytes) : Prog (Play ByteMove.Run.Tri) Play.Reply Unit := do
  let _ ← call (.inl (.inr (.committee 0 (rosterOf pk))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inl (.key (wkS 0) (rosterOf pk))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inl (.key (wkS 1) (rosterOf pk))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inl (.key (wkS 2) (rosterOf pk))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inr (.start (wkS 0) (encode (keyTask y)))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inr (.start (wkS 1) (encode (keyTask y)))) : Play ByteMove.Run.Tri)
  let _ ← call (.inl (.inr (.start (wkS 2) (encode (keyTask y)))) : Play ByteMove.Run.Tri)
  pure ()
def wkGrant (j : Sit) (H : Dig) : Grant ByteMove.Run.Tri := ⟨j, true, ⟨[], [], 0, 0, []⟩, List.ofFn H, True⟩
def wkHeld (pk : Sit → Bytes) (H : Dig) (y : Bytes) : Hosts ByteMove.Run.Tri :=
  let d₁ := wbRostered ({ pk := pk } : Hosts ByteMove.Run.Tri) 0 (rosterOf pk) H
  let d₄ := wbGranted (wbGranted (wbGranted d₁ (wkS 0) (rosterOf pk) H) (wkS 1) (rosterOf pk) H) (wkS 2) (rosterOf pk) H
  wbMade (wbMade (wbMade d₄ (wkS 0) (keyTask y) (wkGrant (wkS 0) H) y) (wkS 1) (keyTask y) (wkGrant (wkS 1) H) y) (wkS 2)
    (keyTask y) (wkGrant (wkS 2) H) y
theorem wk_decode (h : Bytes → Dig) (pk : Sit → Bytes) : decodeParts (encode (keyTask (yOf h pk))) = some (keyTask (yOf h pk)) :=
  ByteMove.Run.Ideal.decode_short (by simp [keyTask]) (by simp only [keyTask, List.forall_mem_cons, yOf, hashOf, List.length_ofFn]; decide)

def wkGranted (pk : Sit → Bytes) (H : Dig) : Hosts ByteMove.Run.Tri :=
  wbGranted (wbGranted (wbGranted (wbRostered ({ pk := pk } : Hosts ByteMove.Run.Tri) 0 (rosterOf pk) H) (wkS 0) (rosterOf pk) H)
    (wkS 1) (rosterOf pk) H) (wkS 2) (rosterOf pk) H
theorem wk_grants (pk : Sit → Bytes) (H : Dig) :
    (wkGranted pk H).grants = [wkGrant (wkS 2) H, wkGrant (wkS 1) H, wkGrant (wkS 0) H] := by
  simp [wkGranted, wbGranted, wbRostered, wkGrant, wkS]
theorem wk_grants' (pk : Sit → Bytes) (H : Dig) :
    (wkGranted pk H).grants = ([2, 1, 0] : List (Fin 3)).map fun j => wkGrant (wkS j) H := wk_grants pk H
theorem wk_find (H : Dig) (y : Bytes) (hy : List.ofFn H = y) (i : Fin 3) (l : List (Fin 3)) (hl : i ∈ l) (hn : l.Nodup) :
    (l.map fun j => wkGrant (wkS j) H).find? (fun γ => decide (γ.host = kit.host (wkS i) ∧ γ.joins = true ∧ γ.r.name = [] ∧
      γ.new = y)) = some (wkGrant (wkS i) H) := by
  induction l with
  | nil => exact absurd hl List.not_mem_nil
  | cons a l ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases e : a = i
    · subst e
      have d : decide ((wkGrant (wkS a) H).host = kit.host (wkS a) ∧ (wkGrant (wkS a) H).joins = true ∧
          (wkGrant (wkS a) H).r.name = [] ∧ (wkGrant (wkS a) H).new = y) = true := decide_eq_true ⟨rfl, rfl, rfl, hy⟩
      rw [d]
    · have hi : i ∈ l := (List.mem_cons.1 hl).resolve_left (Ne.symm e)
      have ne : wkS a ≠ wkS i := fun h => e (Fin.ext (by simpa [wkS] using congrArg Fin.val h))
      simp only [wkGrant, kit, id, ne, false_and, decide_false]
      exact ih hi (List.nodup_cons.1 hn).2
theorem wk_erase (H : Dig) (i : Fin 3) (l : List (Fin 3)) :
    (l.map fun j => wkGrant (wkS j) H).erase (wkGrant (wkS i) H) = (l.erase i).map fun j => wkGrant (wkS j) H := by
  have inj : Function.Injective fun j : Fin 3 => wkGrant (wkS j) H := fun a b h => by
    have := congrArg (fun γ : Grant ByteMove.Run.Tri => γ.host.val) h
    exact Fin.ext (by simpa [wkGrant, wkS] using this)
  exact (List.map_erase inj l).symm
variable {tab : ByteMove.Wit.Tab kit} {g₀ : (z : Box.Ora) → z.Ans} {h : Bytes → Dig} {L : ByteMove.Run.Low ByteMove.Run.Below g₀ h}
  {pk : Sit → Bytes}

theorem wk_begin (W : Walks) (u : Sound tab L) (pz : PrZero kit tab) (ky : ByteMove.Run.Keys pk) {m : ByteMove.Run.Below}
    (hf : (pk, (({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2) ∈ (fixed tab (raise ((ByteMove.Wit.Γ kit).first ()))).support)
    (c : L.core m = .init) (r : 6 ≤ L.room m) (k₀ : KInv ({ pk := pk } : Wires ByteMove.Run.Tri) m) {Lv : ℕ} (g : (z : (whole kit Lv).Z) → (whole kit Lv).V z)
    (hg : ∀ w, (g (.inr w) : (game kit Lv).V w) = tab w) :
    ∃ (l₀ l₇ : Seen (flagOr kit Lv).V) (w₃ : Wires ByteMove.Run.Tri) (m₃ : ByteMove.Run.Below),
      (pk, ((({ pk := pk } : Hosts ByteMove.Run.Tri), ((({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2)), l₀)) ∈
        (fixed g (raise ((whole kit Lv).first ()))).support ∧ Tabled g [] l₀ ∧ Tabled g l₀ l₇ ∧ Begun tab L pk 3 w₃ m₃ ∧
      KInv w₃ m₃ ∧ ∀ (rule refuse : Bool) {β : Type} (cont : Prog (Play ByteMove.Run.Tri) Play.Reply Aim) (hb : CoordinatorProg ByteMove.Run.Tri (β × List ℕ))
        (a : Aim × Option β × Bool) (σ : (whole kit Lv).σ),
        Goes (whole kit Lv) g ((wkHeld pk (wbHash kit g (rosterOf pk)) (yOf h pk), ((w₃, m₃.1), m₃.2)), l₇)
          (meetC kit rule refuse cont hb { parties := [wkS 0, wkS 1, wkS 2] }) a σ →
        Goes (whole kit Lv) g ((({ pk := pk } : Hosts ByteMove.Run.Tri), ((({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2)), l₀)
          (meetC kit rule refuse (wkPre (yOf h pk) pk >>= fun _ => cont) hb {}) a σ := by
  have hH : List.ofFn (wbHash kit g (rosterOf pk)) = yOf h pk := by
    exact congrArg List.ofFn ((hg _).trans (wb_tab_hash u m (encode [label "cohort", rosterOf pk])))
  have hf' : (pk, ((({ pk := pk } : Wires ByteMove.Run.Tri), m.1), m.2)) ∈
      (fixed (fun w => (g (.inr w) : (game kit Lv).V w)) (raise ((game kit Lv).first ()))).support := by
    rw [wp_first_game, show (fun w => (g (.inr w) : (game kit Lv).V w)) = tab from funext hg]; exact hf
  obtain ⟨l₀, h0, t0⟩ := wk_first kit hf'
  obtain ⟨m₁, tr, b0⟩ := wb_roster_begun W u ky ⟨_, [], hf, .nil _⟩ c r
  obtain ⟨y0, k0, m₂, t₀, b1⟩ := wb_begun_step W u ky (wkS 0) b0
  obtain ⟨y1, k1, m₃, t₁, b2⟩ := wb_begun_step W u ky (wkS 1) b1
  obtain ⟨y2, k2, m₄, t₂, b3⟩ := wb_begun_step W u ky (wkS 2) b2
  have bs {x : ByteMove ByteMove.Run.Tri} {z z' : (game kit Lv).σ} {y' : x.Reply} (ans : ByteMove.Wit.Answers kit tab z x y' z') :
      BStep kit Lv g x z y' z' := (kl_bstep kit Lv g tab hg).2 ans
  set H := wbHash kit g (rosterOf pk) with eH
  set y := yOf h pk with ey
  have hr (j : Fin 3) (d : Hosts ByteMove.Run.Tri) (e : d.committees = [(0, List.ofFn H)]) :
      (ByteMove.Run.Tri.committee (wkS j), y) ∈ d.committees := by
    rw [e, ByteMove.Run.Ideal.home_zero, hH]; exact List.mem_singleton_self _
  let d₀ : Hosts ByteMove.Run.Tri := { pk := pk }
  let d₁ := wbRostered d₀ 0 (rosterOf pk) H
  let d₂ := wbGranted d₁ (wkS 0) (rosterOf pk) H
  let d₃ := wbGranted d₂ (wkS 1) (rosterOf pk) H
  let d₄ := wbGranted d₃ (wkS 2) (rosterOf pk) H
  have g4 : d₄.grants = ([2, 1, 0] : List (Fin 3)).map fun j => wkGrant (wkS j) H := wk_grants' pk H
  let d₅ := wbMade d₄ (wkS 0) (keyTask y) (wkGrant (wkS 0) H) y
  have g5 : d₅.grants = ([2, 1] : List (Fin 3)).map fun j => wkGrant (wkS j) H := by
    show d₄.grants.erase _ = _; rw [g4, wk_erase]; rfl
  let d₆ := wbMade d₅ (wkS 1) (keyTask y) (wkGrant (wkS 1) H) y
  have g6 : d₆.grants = ([2] : List (Fin 3)).map fun j => wkGrant (wkS j) H := by
    show d₅.grants.erase _ = _; rw [g5, wk_erase]; rfl
  have f4 := wk_find H y hH 0 [2, 1, 0] (by decide) (by decide)
  have f5 := wk_find H y hH 1 [2, 1] (by decide) (by decide)
  have f6 := wk_find H y hH 2 [2] (by decide) (by decide)
  rw [← g4] at f4; rw [← g5] at f5; rw [← g6] at f6
  obtain ⟨l₁, s1, t1⟩ := wk_walk kit (wbw_roster kit g 0 (rosterOf pk) [] d₀ (bs (answers u trivial tr))) l₀
  obtain ⟨l₂, s2, t2⟩ := wk_walk kit (wbw_key kit g (wkS 0) (rosterOf pk) d₁ rfl _) l₁
  obtain ⟨l₃, s3, t3⟩ := wk_walk kit (wbw_key kit g (wkS 1) (rosterOf pk) d₂ rfl _) l₂
  obtain ⟨l₄, s4, t4⟩ := wk_walk kit (wbw_key kit g (wkS 2) (rosterOf pk) d₃ rfl _) l₃
  obtain ⟨l₅, s5, t5⟩ := wk_walk kit (wbw_make kit g (wkS 0) _ _ _ _ _ _ d₄ _ (wk_decode h pk) (hr 0 d₄ rfl) f4 trivial
    (bs (answers u trivial t₀))) l₄
  obtain ⟨l₆, s6, t6⟩ := wk_walk kit (wbw_make kit g (wkS 1) _ _ _ _ _ _ d₅ _ (wk_decode h pk) (hr 1 d₅ rfl) f5 trivial
    (bs (answers u trivial t₁))) l₅
  obtain ⟨l₇, s7, t7⟩ := wk_walk kit (wbw_make kit g (wkS 2) _ _ _ _ _ _ d₆ _ (wk_decode h pk) (hr 2 d₆ rfl) f6 trivial
    (bs (answers u trivial t₂))) l₆
  refine ⟨l₀, l₇, _, m₄, h0, t0, tabled_trans t1 (tabled_trans t2 (tabled_trans t3 (tabled_trans t4 (tabled_trans t5
    (tabled_trans t6 t7))))), b3, kinv_start_key pz u t₂ rfl (kinv_start_key pz u t₁ rfl (kinv_start_key pz u t₀ rfl
      (kinv_roster pz u tr rfl k₀))), fun rule refuse β cont hb a σ hgo => ?_⟩
  exact wp_goes kit rfl s1 (wp_goes kit rfl s2 (wp_goes kit rfl s3 (wp_goes kit rfl s4 (wp_goes kit rfl s5
    (wp_goes kit rfl s6 (wp_goes kit rfl s7 hgo))))))
end MoulinMajority.OnBytes.Witness
