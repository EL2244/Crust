import ExactSeeds.Robust.Witness.PointsPlayAccount
/-! # The game on points can be played

Four holders share a key, and holder 0 is corrupt. A short program makes one batch and starts one run at the holders 1 and 2, beside holder 0.
The three points of each bundle decode to the high bits of the attempt, and the message is then marked as signed. Holder 1 gives an account on
all its bundles, and the answers of the holders 2 and 3 clear it. A second program starts holder 1 alone. If a bundle may have one slot more,
it reads the high bits before the quorum. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls.Choices
open Classical Finset Function Common Engine Proof Account
open RobustTools (Checks)
open Shares (Rg bitOf)
open Play (four)
variable {G : Engine four} {ρ : Rule} (x : Choices G ρ) (W : World)

/-- The bits of the high part `w₁` of the attempt. -/
def highBits (A : Mat) (h : Held ρ) (k : Fin (6 * 256)) (i : Fin 4) : ZMod 2 := bitOf (tops (A.app (modq (h.nonce (0, 0)))) k) i
/-- The bundles of all places of Top. -/
def bundles (t₀ : Vec 6 Fq) (a : Fin G.most) (g g₀ : G.Dg) : List (Fin G.room) :=
  (univ.image fun p : Fin (6 * 256) × Fin 4 => ((x.view g g₀).pos t₀ .two (topAt a p.1 p.2)).1).toList
/-- The round that holder 1 has sent, as the program notes it from the answer `o`. -/
def noted (g g₀ : G.Dg) (o : G.Answer ρ) : G.Mem ρ :=
  x.running g (fun _ _ => []) fun _ => [⟨0, x.view g g₀, match o with | .sent y _ => y | _ => 0, none⟩]
/-- Holder 1 has given its account, and the line through the answers of the holders 2 and 3 is zero at its point, in each ring. -/
def Cleared (o o₂ o₃ : G.Answer ρ) : Prop := ∃ t z₂ z₃, o = .proved (some t) ∧ o₂ = .value z₂ ∧ o₃ = .value z₃ ∧
  ∀ c, (G.ptsK c).weight ((G.ptsK c).x 1) {2, 3} 2 * z₂ c + (G.ptsK c).weight ((G.ptsK c).x 1) {2, 3} 3 * z₃ c = 0
/-- The program. It gives the decoded bits of Top if both honest holders have sent a message, and whether the account is cleared. -/
def play (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2) × Prop) :=
  x.prepare W x.msg fun g => ask W (.start 1 x.request x.lays) >>= fun o₁ => ask W (.start 2 x.request x.lays) >>= fun o₂ =>
  hashes W (x.naming g) >>= fun g₀ =>
  let l := items (x.bundles pk.2 a g g₀)
  ask W (.account 1 l) >>= fun o => hashes W (stating (x.noted g g₀ o₁) pk 1 l) >>= fun st =>
  let y := summary 1 st ((x.noted g g₀ o₁).claim pk.1.2 pk.2 1 l) (match o with | .proved (some t) => t | _ => [])
  ask W (.answer 2 y) >>= fun p₂ => ask W (.answer 3 y) >>= fun p₃ =>
  pure (match o₁, o₂ with
    | .sent .., .sent .. => some (readAll pk.2 (x.view g g₀) a (x.packets pk g g₀ ![.refused, o₁, o₂, .refused]))
    | _, _ => none, Cleared o p₂ p₃)
/-- The program calls `H'` once on a name, starts two runs, and asks for one offer, one account and two answers. -/
theorem play_counts (a pk) : Counts.Bound (G := G) ⟨1, 0, 0, 0, 2, 1, 0, 0, 1, 2⟩ (x.play W a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> iterate 18 refine calls_step rfl fun _ => ?_
  all_goals trivial
/-- The second program starts holder 1 alone, and reads Top from its points and those of holder 0. Holder 2 has approved `m'`. -/
def early (m' : Bytes) (a : Fin G.most) (pk : Online.Key) : G.Caller ρ W (Option (Fin (6 * 256) → Fin 4 → ZMod 2)) :=
  x.prepare W m' fun g => ask W (.start 1 x.request x.lays) >>= fun o => hashes W (x.naming g) >>= fun g₀ =>
  pure (match o with
    | .sent .. => some (readEarly pk.2 (x.view g g₀) a (x.packets pk g g₀ fun _ => o) {0, 1})
    | _ => none)
theorem early_counts (m' a pk) : Counts.Bound (G := G) ⟨1, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ (x.early W m' a pk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> iterate 13 refine calls_step rfl fun _ => ?_
  all_goals trivial

theorem active_zero {g g₀ : G.Dg} {b : ℕ} (h : (x.view g g₀).Active b) : b = 0 := by
  obtain ⟨_, _, e, l, -⟩ := h
  cases e
  exact Nat.lt_one_iff.1 l
variable {cap : ℕ} (a : Rho × Mat) (s : Pair)
/-- **The run reaches a packed Top, and an account is cleared.** On an engine that fits with holder 0 corrupt, whatever the layouts, the
streams, the draws and the oracle are, the holders 1 and 2 send Top. Their points and those of holder 0 decode to the bits of `w₁`. Holder 1 gives
an account on all its bundles, two holders answer and clear it, the message is marked as signed, and no pair is given. -/
theorem play_top (F : G.Fits) (hc : G.corrupt = {0}) (l : 0 < G.most) (rows : 6 * 256 * 4 ≤ G.cap) (cp : 1 ≤ cap) (hid : G.Streams) :
    Leaves (fun y => y.1.1 = some (highBits a.2 y.2.2.1.values) ∧ y.1.2 ∧ y.2.2.1.signed = [x.msg] ∧ y.2.2.1.given = [])
      (ends ρ W cap a s hid (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.prepare_leaves W cap a s hid hc cp _ fun g st T r => ?_
  refine .step (x.host_start W cap a s hid l g (fun _ _ => []) (fun _ => []) T (x.rules_one W cap a s hc r)) ?_
  rintro ⟨_, T⟩ ⟨g₀, R, e, -, rfl⟩
  refine .step (x.host_start W cap a s hid l g R _ T (x.rules_two W cap a s hc r)) ?_
  rintro ⟨_, T⟩ ⟨_, R', e', grow, rfl⟩
  obtain rfl := Option.some.inj ((grow _ _ e).symm.trans e')
  refine hashes_again W cap a s hid e' ?_
  dsimp only
  generalize hL : update (β := fun _ : G.H => List G.Said) _ 2 _ = L
  generalize hB : x.bundles (image a.2 s) ⟨0, l⟩ g g₀ = B
  have tr : (x.running g R' L).trail 1 = [⟨0, x.view g g₀, x.said a s hid g g₀ st.values 1, none⟩] := by subst hL; rfl
  have top := x.view_top (image a.2 s) g g₀
  have sent : ∀ n ∈ B, (x.view g g₀).Sends (image a.2 s) (.packed n : G.Elem .two) := fun n hn => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_toList.1 (hB ▸ hn))
    exact ⟨_, top_mem top (x.view_active g g₀) p.1 p.2⟩
  have capped := claim_capped (A := a.2) tr top rfl B (hB ▸ ((length_toList _).trans_le card_image_le).trans (by simpa using rows))
  have same := stating_congr (m' := x.noted g g₀ (.sent (x.said a s hid g g₀ st.values 1) none)) tr (a, image a.2 s) (items B)
  have sound (g') := claim_sound (A := a.2) tr top rfl B (h := Account.hand (x.dealt a s g st.values) (hid.mix (x.passed g).streams) 1 g'
    ((x.running g R' L).claim a.2 (image a.2 s) 1 (items B)) 1) sent rfl
  refine .step (host_account W cap a s hid _ (x.both st, _) rfl (by simp [tr]) (fun c y hy => ?_) capped (fun _ => rfl)
    (claim_flat tr top rfl B) (fun g' => sound g' _) T) ?_
  · cases c
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
      exact ⟨⟨0, x.view g g₀, x.said a s hid g g₀ st.values 1, none⟩, congrArg (·[0]?) tr, sent n hn⟩
    all_goals exact (List.not_mem_nil hy).elim
  rintro ⟨_, T⟩ ⟨st', sm, t, e₁, e₂, -, len, ok, rfl⟩
  refine hashes_again W cap a s hid (same.2 T st' e₁) ?_
  have adm (m' : G.Mem ρ) (k : m'.passed = (x.passed g).passed ∧ m'.reqs = (x.passed g).reqs) :=
    claim_admitted (A := a.2) tr top rfl B (m' := m') (fun b act k' i => by
      obtain rfl := x.active_zero act
      refine (⟨?_, Play.stock, congrArg (·[0]?) k.2, Nat.one_pos⟩ : m'.passed 0 ∧ ∃ r ∈ m'.reqs[0]?, 0 < r.attempts.length)
      simp [k.1, passed]) st' t
  erw [← same.1]
  refine .step (host_answer W cap a s hid _ _ (Option.some_ne_none _) (by simp [hc]) (adm _ ⟨rfl, rfl⟩) e₂ (by simp [Account.given, summary])) ?_
  rintro _ rfl
  refine .step (host_answer W cap a s hid _ _ (Option.some_ne_none _) (by simp [hc]) (adm _ ⟨rfl, rfl⟩) e₂ (by simp [Account.given, summary])) ?_
  rintro _ rfl
  refine ⟨congrArg some (funext₂ fun k i => ?_), ⟨t, _, _, rfl, rfl, rfl, fun c => ?_⟩, congrArg _ r.signed, r.given⟩
  · refine read_all (A := a.2) (d := x.dealt a s g st.values) (t := hid.mix (x.passed g).streams) (a := ⟨0, l⟩) top
      (bundled F.engine (by decide : 2 * 1 < 3)) (x.view_active g g₀) (by decide : 3 - 2 * 1 + 1 ≤ 3)
      (fun j hj => x.packets_eq a s hid F.corrupt hc fun z => ?_) k i
    rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j ≠ 0 → j = 1 ∨ j = 2) j hj z with rfl | rfl <;> rfl
  · have := (reply_shares (x.dealt a s g st.values) (hid.mix (x.passed g).streams) (adm (x.passed g) ⟨rfl, rfl⟩ c) sm).interpolate
      (P := {2, 3}) (Set.subset_univ _) (by decide : 1 < #({2, 3} : Finset (Fin 4)))
    rw [sum_pair (by decide : (2 : Fin 4) ≠ 3)] at this
    exact this.trans (RobustTools.Proof.trueAccount _ _ t _ (accounts_ok F.engine) capped.1 len ok (sound st' _) c)
/-- The same in the game: with chance one the program decodes Top to the bits of `w₁`, the account is cleared, the message is marked as signed,
and no pair is given. -/
theorem play_signs (F : G.Fits) (hc : G.corrupt = {0}) (l : 0 < G.most) (rows : 6 * 256 * 4 ≤ G.cap) (cp : 1 ≤ cap) :
    Leaves (fun y => y.1.1 = some (highBits a.2 y.2.2.2) ∧ y.1.2 ∧ y.2.1 = [x.msg] ∧ y.2.2.1 = [])
      (G.onPoints ρ W cap a s (x.play W ⟨0, l⟩ (a, image a.2 s))) := by
  rw [onPoints_eq]
  exact fun hid => leaves_bind (k := fun y => pure _) (x.play_top W a s F hc l rows cp hid) fun _ h => h
/-- If the bundles of Top have two slots among three online parties, and all bits stand in one slot, one honest start shows them. -/
theorem early_top (p : Bundled G 3 2) (two : ∀ D h, ∀ y ∈ D, #(G.zone .two 1 D h (G.pos .two 1 D h y).1) = 2) (c : G.corrupt ⊆ G.plus.1)
    (hc : G.corrupt = {0}) (l : 0 < G.most) (cp : 1 ≤ cap) {L : G.Lay} (lay : x.lays = [L]) {n} (one : ∀ k i, L.1.top k i = n) (m' hid) :
    Leaves (fun y => y.1 = some (highBits a.2 y.2.2.1.values) ∧ y.2.2.1.signed = [] ∧ y.2.2.1.settled (0, 0) = none ∧
        ¬ Quorum {0} y.2.2.1 x.request)
      (ends ρ W cap a s hid (x.early W m' ⟨0, l⟩ (a, image a.2 s))) := by
  refine x.prepare_leaves W cap a s hid hc cp _ fun g st T r => ?_
  refine .step (x.host_start W cap a s hid l g (fun _ _ => []) (fun _ => []) T (x.rules_one W cap a s hc r)) ?_
  rintro ⟨_, T⟩ ⟨g₀, R, e, -, rfl⟩
  refine hashes_again W cap a s hid e ?_
  have top := x.view_top (image a.2 s) g g₀
  refine ⟨congrArg some (funext₂ fun k i => ?_), r.signed, r.settled, Play.not_quorum ({0, 1} : Finset (Fin 4)) (by decide) fun j hj => ?_⟩
  · refine read_early (A := a.2) (d := x.dealt a s g st.values) (t := hid.mix (x.passed g).streams) (a := ⟨0, l⟩) top p
      (x.view_active g g₀) (by decide : 2 + 1 ≤ 3) (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2}) (fun k i => ?_) (s := n) (fun b act k i => ?_)
      (fun j hj => x.packets_eq a s hid c hc fun z => ?_) k i
    · exact (by decide : 3 < 2 + 2).trans_eq (congrArg _ (two _ _ _ (mem_filter.1 (top_mem top (x.view_active g g₀) k i)).1).symm)
    · obtain rfl := x.active_zero act
      change (x.lays.getD 0 _).1.top k i = n
      rw [lay]; exact one k i
    · obtain rfl : j = 1 := by simpa [z] using hj
      rfl
  · rcases (by decide : ∀ j : Fin 4, j ∉ ({0, 1} : Finset (Fin 4)) → j = 2 ∨ j = 3) j hj with rfl | rfl
    exacts [⟨by decide, r.second.2.1⟩, ⟨by decide, r.third.2⟩]
end ExactSeeds.Robust.Witness.Controls.Choices
