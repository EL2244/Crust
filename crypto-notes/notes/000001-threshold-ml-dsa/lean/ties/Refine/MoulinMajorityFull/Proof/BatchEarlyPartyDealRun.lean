import Refine.MoulinMajorityFull.Proof.BatchEarlyPartySend
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.PostPlan
open Common Refine.MoulinMajorityFull.Batch
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def dithersOf (H : Here G) : List Pair :=
  H.seeds.zipIdx.map fun p => ditherOf H.l.task.roundingRow (nth fun j : Fin 8 =>
    X.toTables.call (.g (label "dither") (encode (p.1 :: H.l.dither p.2 ++ [le 2 j]))))

def tailTaken (H : Here G) (y : Landing G) : ℕ :=
  (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 (fun z => (List.range H.l.live).countP fun n => (z 0 n).1 = 1)

def tailOneX (H : Here G) (y : Landing G) : Here G :=
  let H1 : Here G := { H with received := H.l.task.receives y.n H.received (H.l.received y.x), dither := fun c => (dithersOf H).getD c 0 }
  { H1 with l := { H.l with taken := tailTaken H y }, past := y.r :: H.past }

theorem tail_one_ends (K : Kem) (y : Landing G) (H : Here G) (l : Line) (h1 : y.n = 1) :
    EndsR X.toTables (Here.takeTail K y) H l (.ok ((y.r, y.lst), tailOneX H y)) l := by
  unfold Here.takeTail
  refine endsR_bind_ok (endsR_get H l) ?_
  simp only [h1, show (1 : ℕ) ≠ 0 by decide, false_and, if_false, if_true, show (1 : ℕ) ≠ 22 by decide]
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_mapM_quiet (X := X.toTables)
    (fun (p : Bytes × ℕ) => match p with
      | (y', c) => (fun v => ditherOf H.l.task.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y' :: H.l.dither c ++ [le 2 j]))
    (fun p => ditherOf H.l.task.roundingRow (nth fun j : Fin 8 =>
      X.toTables.call (.g (label "dither") (encode (p.1 :: H.l.dither p.2 ++ [le 2 j])))))
    H.seeds.zipIdx l fun p _ l' => by
      rcases p with ⟨y', c⟩
      simp only [gAt]
      exact endsP_map (endsP_each 8 (fun j => query (.fn (.g (label "dither") (encode (y' :: H.l.dither c ++ [le 2 j])))))
        (fun j => X.toTables.call (.g (label "dither") (encode (y' :: H.l.dither c ++ [le 2 j])))) l'
        fun i l => endsP_query (ends_fn _ _)) (fun v => ditherOf H.l.task.roundingRow (nth v)))) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_set _ _ _) ?_
  rw [tailOneX, h1]
  exact endsR_pure _ _ _

omit X in
theorem takeHead_nu_one (T : Tables) (common private' : Bytes) (S H' : Here G) (y : Landing G) (l l' : Line) (h1 : S.l.n = 1)
    (h : exec T (Run.prog (Here.takeHead common private') S) l = (.ok (.ok (y, H')), l')) : H'.l.ditherSalt = y.x.word := by
  unfold Here.takeHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok T _ _ S l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq T S H₁ a l l₁ hg
  try dsimp only at h2
  clear h
  split at h2
  · split at h2
    · obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt T _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt T _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok T _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq T _ _ _ _ _ _ hs
        obtain ⟨hy, rfl, -⟩ := exec_pure_eq T _ _ _ _ _ _ h2
        subst hy
        exact if_pos h1
    · obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
      try dsimp only at h2
      split at h2
      · split at h2
        · exact absurd h2 (exec_lift_halt T _ _ _ _ _)
        · obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
          exact absurd h2 (exec_lift_halt T _ _ _ _ _)
      · obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok T _ _ _ _ _ _ h2
        obtain ⟨rfl, -⟩ := exec_set_eq T _ _ _ _ _ _ hs
        obtain ⟨hy, rfl, -⟩ := exec_pure_eq T _ _ _ _ _ _ h2
        subst hy
        exact if_pos h1
  · exact absurd h2 (exec_lift_halt T _ _ _ _ _)

omit X in
theorem sendHead_nu_one (T : Tables) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H H' : Here G)
    (y : Landing G) (l l' : Line) (h1 : H.l.n = 1)
    (h : exec T (Run.prog (Here.sendHead b echo lists spread step) H) l = (.ok (.ok (.done y, H')), l')) :
    H'.l.ditherSalt = y.x.word := by
  unfold Here.sendHead at h
  obtain ⟨a, H₁, l₁, hg, h2⟩ := exec_bind_ok T _ _ H l l' _ h
  obtain ⟨rfl, rfl, rfl⟩ := exec_get_eq T H H₁ a l l₁ hg
  clear h
  try dsimp only at h2
  obtain ⟨_, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
  try dsimp only at h2
  obtain ⟨_, H₂, l₂, hs, h2⟩ := exec_bind_ok T _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := exec_set_eq T _ _ _ _ _ _ hs
  try dsimp only at h2
  split at h2
  · obtain ⟨hv, -, -⟩ := exec_pure_eq T _ _ _ _ _ _ h2
    cases hv
  · obtain ⟨got, _, h2⟩ := exec_lift_bind T _ _ _ _ _ _ h2
    try dsimp only at h2
    split at h2
    · exact absurd h2 (ended_exec T _ _ _ _ _)
    · rw [map_eq_pure_bind] at h2
      obtain ⟨y', H₃, l₃, ht, h3⟩ := exec_bind_ok T _ _ _ _ _ _ h2
      obtain ⟨hv, rfl, -⟩ := exec_pure_eq T _ _ _ _ _ _ h3
      have hn1 : ∀ S : Here G, (S.staged step).l.n = S.l.n := fun S => by simp only [Here.staged]
      cases hv
      exact takeHead_nu_one T _ _ _ _ _ _ _ (by simp only [hn1]; exact h1) ht

theorem meets_party_send_one {T L : Type} {line : L → Line} (K : Kem)
    {c : Aeneas.Std.Result (core.result.Result T End × L)} {b : Message G} {e : Finset (Party G)} {li sp : Bool}
    {st : Step} {H : Here G} {l : Line} {Q : T → L → Landing G → Here G → Prop}
    (h : Meets X.toTables line endKind c ((Here.sendHead b e li sp st).run H) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hn : H.l.n = 1) :
    Meets X.toTables line endKind c ((sendAfter (partyRole K) b e li sp st).run H) l fun r L' v => ∃ d y H',
      r = .Ok d ∧ v.1 = .done (y.r, y.lst) ∧ Q d L' y H' ∧ v.2 = tailOneX H' y ∧ Kept H H' ∧ y.n = H.l.n ∧
      H'.l.n = H.l.n + 1 ∧ H'.streams = H.streams ∧ H'.past = H.past ∧ H'.l.ditherSalt = y.x.word := by
  rw [party_sendAfter_eq]
  unfold Meets at h ⊢
  intro hg
  rw [send_prog] at hg ⊢
  rw [pointsAsked_bind] at hg
  have hh := h fun z hz => hg z (List.mem_append_left _ hz)
  rw [exec_bind]
  rcases he : exec X.toTables ((Here.sendHead b e li sp st).run H).run l with ⟨(hr | ⟨v, s1⟩) | _ | _, l1⟩ <;>
    simp only [partyRole] at he ⊢ <;> rw [he] at hh ⊢
  · exact hh
  · obtain ⟨t, L', hc, hl, d, y, rfl, rfl, hQ⟩ := hh
    obtain ⟨hk, hnx, hyn⟩ := sendHead_kept X.toTables b e li sp st H s1 y l l1 (by omega) he
    obtain ⟨k1, -, -, k4⟩ := sendHead_keeps X.toTables b e li sp st H s1 y l l1 he
    have ht := (tail_one_ends K y s1 l1 (by omega)).1
    simp only [Run.prog] at ht
    dsimp only
    rw [exec_map, ht]
    exact ⟨_, L', hc, hl, d, y, s1, rfl, rfl, hQ, rfl, hk, hyn, hnx, k1, k4,
      sendHead_nu_one X.toTables b e li sp st H s1 y l l1 hn he⟩
  · exact hh
  · trivial

end Refine.MoulinMajorityFull
