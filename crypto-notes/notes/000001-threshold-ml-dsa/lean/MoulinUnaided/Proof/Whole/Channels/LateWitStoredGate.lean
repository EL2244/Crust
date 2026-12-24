import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredGateLoop
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPlan
open MoulinUnaided.Box MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed walk_inside)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : MoulinUnaided.Whole.LatticeCommit.ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {s : Crs (E G)} {X : Board k}
  {c : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

theorem Rest.beyond {giv} (B : Rest K dr sl ρ₀ cs giv r y X) (len : cs.length = 21) (pos : 0 < (seatsOf (G := G) ρ₀).length)
    (hr : ∀ j ∈ (task (G := G) ρ₀).old, (r j).isLeft) {v} (h1 : v.lost = X.v.lost) (h2 : v.keys = X.v.keys) :
    Beyond k ρ₀ dr sl cs [] (X.opened ρ₀ cs v) := by
  have ne : cs ≠ [] := fun e => by simp [e] at len
  have rid' {c j} (hc : (seatsOf (G := G) ρ₀)[c]? = some j) : X.u.rid c = some (rid k ρ₀) := (B.seat c j hc).1.rid.2.trans (if_neg ne)
  have inl (w j) : (X.opened ρ₀ cs v).u.rings (.inl w, j) = X.u.rings (.inl w, j) := by simp [Board.opened, Notes.keep]
  have e := B.glob.extra
  refine ⟨len, ⟨B.glob.len, fun c j hc => ?_⟩, B.glob.runs, ⟨rfl, B.glob.bare.2.2⟩, fun c => ?_, fun c l => ?_,
    fun a ha => .inl (B.glob.held a ha), fun y hy => absurd (B.glob.bare.2.1 ▸ hy : _ ∈ []) List.not_mem_nil,
    ⟨B.glob.out.1, h1.trans B.glob.out.2⟩, fun j hj i hi => ?_, fun j hj => ?_,
    fun w j hw => (inl w j).trans (e.rings _ j fun q => hw (Sum.inl.inj q)), e.used, ⟨e.made, e.sent⟩, fun c hc => ?_, e.kept,
    fun y hy => let ⟨_, _, q⟩ := B.glob.sent y hy; q ▸ rfl⟩
  · obtain ⟨a, ha, e1, e2, -⟩ := (B.seat c j hc).1.run
    have := seen_of ha
    rw [e1, e2, show waits (r j) = none by have := hr j (seat_old hc); rcases q : r j with _ | _ <;> simp_all [waits]] at this
    exact this
  · by_cases l : c < (seatsOf (G := G) ρ₀).length
    · have p := (B.seat c _ (List.getElem?_eq_getElem l)).1.rid
      exact ⟨p.1.trans p.2.symm, (p.2.trans (if_neg ne)).trans (if_pos l).symm⟩
    · have p := e.high c (not_lt.1 l)
      exact ⟨p.1.trans p.2.symm, p.2.trans (if_neg l).symm⟩
  · exact (B.seat c _ (List.getElem?_eq_getElem l)).1.met (by omega)
  · obtain ⟨c, hc⟩ := Enter.place_of (mem_all.2 hj)
    have q := B.glob.keys c j hc (by simp [rid' hc]) i hi
    have ek : (X.opened ρ₀ cs v).u.key (.inl (rid k ρ₀)) j i = X.u.key (.inl (rid k ρ₀)) j i := by
      rw [Notes.key, inl, Notes.key]
    rw [ek]
    exact ⟨h2 ▸ q.1, Eq.trans (show v.key _ = X.v.key _ by rw [Vault.key, Vault.key, h2]) q.2⟩
  · obtain ⟨c, hc⟩ := Enter.place_of (mem_all.2 hj)
    have q : (X.opened ρ₀ cs v).u.rings (.inr 0, j) = X.u.rings (.inl (rid k ρ₀), j) := by
      simp [Board.opened, Notes.keep, e.rings (.inr 0) j nofun, show j ∈ (task (G := G) ρ₀).new from hj]
    exact ⟨q ▸ e.ring c j hc (by simp [rid' hc]), q.trans (inl _ j).symm⟩
  · have : c = 0 := by simpa [Board.opened, B.glob.passed] using hc
    exact this ▸ pos.trans_eq B.glob.len.symm
def entered (D : Scene (E G)) (a : MoulinUnaided.Box.Party G → Kept (E G)) (out : Results) (σ : MoulinUnaided.Box.Party G → Engine.Points (E G)) : Outputs (E G) :=
  ⟨D.t, out.told, fun j => out.held.map (D.share j (if j ∈ D.t.old then (a j).σ else 0)),
    fun j => if j ∈ D.t.new then (a j).given else ∑ i ∈ D.t.old \ (E G).C, σ i (some j), fun j => if j ∈ D.t.old then (a j).lo.2.2 else 0⟩
theorem Rest.entry {past a out σ} (B : Rest K dr sl ρ₀ cs (gave past) r y X) (hr : ∀ j ∈ (task (G := G) ρ₀).old, r j = .inl (some (a j)))
    (hk : ∀ j ∈ (task (G := G) ρ₀).old, Enter.Keeps (past j) (a j)) (ho : One ρ₀ X cs σ) (h0 : (seatsOf ρ₀)[0]? = some h)
    (hout : (a h).out = some out) : ∀ b ∈ X.w.runs[0]?, X.w.entry (ρ k) s b = some (entered (scene (ρ k) s (task ρ₀)) a out σ) := by
  have each (b) (hb : b ∈ X.w.runs) : b.party ∈ (task (G := G) ρ₀).old ∧ b.kept = some (a b.party) ∧ b.given = (a b.party).given := by
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    have hl : c < (seatsOf (G := G) ρ₀).length := B.glob.len ▸ (List.getElem?_eq_some_iff.1 hc).1
    have hs := List.getElem?_eq_getElem hl
    obtain ⟨b₂, hb₂, e3, -, -, e4⟩ := (B.seat c _ hs).1.run
    rw [hr _ (seat_old hs)] at hb₂
    obtain rfl := Option.some.inj (hc.symm.trans hb₂)
    obtain ⟨r1, r2, rest, e6, e7⟩ := hk _ (seat_old hs)
    exact ⟨by simpa [landed, e3] using seat_old hs, by simp [landed, e3], by simp [landed, e3, e4, e6, e7, gave]⟩
  have run (j) (hj : j ∈ (task (G := G) ρ₀).old) (p : Engine.Run (E G) → Bool) (hp' : ∀ b, p b → b.party = j)
      (hp : ∀ b, b.party = j → b.dg = (task ρ₀, cs) → p b) : ∃ b, X.w.runs.find? p = some b ∧ b.kept = some (a j) ∧ b.given = (a j).given := by
    obtain ⟨c, hc⟩ := Enter.place_of (mem_all.2 hj)
    obtain ⟨b, hb, e1, e2, -⟩ := (B.seat c j hc).1.run
    rw [hr j hj] at hb
    obtain ⟨b', hb'⟩ : ∃ b', X.w.runs.find? p = some b' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨_, List.mem_of_getElem? hb, hp _ e1 e2⟩
    exact ⟨b', hb', hp' _ (List.find?_some hb') ▸ (each b' (List.mem_of_find?_eq_some hb')).2⟩
  have kept (j) : (X.w.run (task ρ₀, cs) j).bind (·.kept) = if j ∈ (task (G := G) ρ₀).old then some (a j) else none := by
    split
    · next hj =>
      obtain ⟨b, hb, e, -⟩ := run j hj (fun b => b.party = j ∧ b.dg = (task ρ₀, cs))
        (fun _ h => (of_decide_eq_true h).1) fun b e e' => decide_eq_true ⟨e, e'⟩
      rw [World.run, hb, Option.bind_some, e]
    · next hj =>
      rw [World.run, List.find?_eq_none.2 fun b hb q => by
        rw [decide_eq_true_eq] at q
        exact hj (q.1 ▸ (each b hb).1)]
      rfl
  have holds (j) : X.w.holds (task ρ₀, cs) j = (entered (scene (ρ k) s (task ρ₀)) a out σ).given j := by
    rw [World.holds]
    refine ite_congr rfl (fun hj => ?_) fun _ => sum_congr rfl fun i hi => ?_
    · obtain ⟨b, hb, -, e⟩ := run j hj (fun b => b.party = j ∧ b.dg.rid.near = (Digest.rid (task ρ₀, cs)).near)
        (fun _ h => (of_decide_eq_true h).1) fun b e e' => decide_eq_true ⟨e, by rw [e']⟩
      rw [hb, ← e]; rfl
    · obtain ⟨τ, -, q, e, -⟩ := ho i (mem_sdiff.1 hi).1
      exact (congrArg (Option.elim · 0 _) q).trans (congrFun e _)
  intro b hb
  obtain ⟨b₀, hb₀, e1, e2, -⟩ := (B.seat 0 h h0).1.run
  rw [hr h (seat_old h0)] at hb₀
  obtain rfl := Option.some.inj (hb₀.symm.trans hb)
  simp only [World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout, kept]
  rw [funext holds]
  refine congrArg some (congrArg₂ (Outputs.mk _ _ · _ ·) (funext fun j => ?_) (funext fun j => ?_)) <;>
    by_cases hj : j ∈ (task (G := G) ρ₀).old <;> simp [hj, scene]
end Moulin.Proof.Late.Wit
