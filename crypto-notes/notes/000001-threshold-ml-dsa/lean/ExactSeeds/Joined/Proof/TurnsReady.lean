import ExactSeeds.Joined.Proof.TurnsClerk
import ExactSeeds.Joined.Proof.BesideRun
/-! # After the batch, the ideal game is ready for each of the runs in turn -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Turns
open Classical Finset Function Common Setup TheRun Aside
open Shares (Engine Wire)
open Shares.Engine (message sealing blinded weighted padding hand)
open Shares.Proof.Trial (Within hot_of_wired)
open Shares.Proof.Setup.Congr (gated_check)
open ExactSeeds.Proof.Runs (Ready laid grown here wired_laid keptLaid_new)

section Views
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {m : G.Mem noRule} {r : RunReq Γ.N} {u : G.Sight} {t : Vec 6 Fq}
/-- The view holds the names of its request, and each gate that it notes is the first of the batch or lies in the request. -/
structure Noting (m : G.Mem noRule) (r : RunReq Γ.N) (u : G.Sight) : Prop where
  req : u.req = r
  names : ∀ (a : ℕ) (x : Name), r.attempts[a]? = some x → (u.seen a).name = x ∧ (u.seen a).tag = m.tag x ∧
    (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some ((u.seen a).kept, (u.seen a).fresh)
  gate : ∀ a, (u.seen a).gate ∈ default :: r.gates
theorem Noting.next (k : Noting m r u) (e ch y) : Noting m r (u.next t e ch y) := by
  refine ⟨k.req, k.names, fun a => ?_⟩
  have old := k.gate a
  simp only [Engine.Sight.next]
  split
  · split_ifs
    · rename_i g _ _
      rw [k.req, List.getD_eq_getElem?_getD]
      cases c : r.gates[g]? with
      | none => exact List.mem_cons_self
      | some z => exact List.mem_cons_of_mem _ (List.mem_of_getElem? c)
    · exact old
  · exact old
theorem noting_first {ρ : Rule} {d : G.Mem ρ} (z : G.Dg)
    (k : ∀ x ∈ r.attempts, d.tag x = m.tag x ∧ ∃ q, (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some q ∧
      (d.reqs[x.1]?).bind (·.attempts[x.2]?) = some q) : Noting m r (d.first r z) := by
  refine ⟨rfl, fun a x e => ?_, fun _ => List.mem_cons_self⟩
  obtain ⟨tg, q, b, b'⟩ := k x (List.mem_of_getElem? e)
  simp [Engine.Mem.first, e, b, b', tg]
/-- On such a view a message reads only what both sides share. -/
theorem Noting.message (K : Noting m r u) {books : List J.Book} {w w' τ τ'} (k : Shared id m books r w w' τ τ')
    (zero : HasGate books default) (A : Mat) (j : G.H) : message A t w' τ' u j = message A t w τ u j := by
  obtain ⟨rfl, names, gate⟩ := K
  have h : Sights id t m { u with view := [] } { u with view := [] } := ⟨(onRun_id _).symm, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
    fun a x e => ⟨(names a x e).1, (names a x e).2.1, (names a x e).2.2, (names a x e).1, rfl, rfl⟩, fun a ⟨g, q⟩ => by
      have : ({ u with view := [] } : G.Sight).step t = .top := rfl
      simp [this] at q⟩
  have gates a j : Gates (u.seen a) (u.seen a) (hand w τ (u.seen a).tag (some j)) (hand w' τ' (u.seen a).tag (some j)) := fun i =>
    (k.wires .long (.gate _ i) ((List.mem_cons.1 (gate a)).elim (· ▸ zero) (k.gates _))).symm
  have toward v : Engine.toward A t w' τ' u v j = Engine.toward A t w τ u v j := by
    funext c
    simp only [Engine.toward, sealing, k.verdict]
    rcases q : u.check t with _ | ⟨y, a⟩
    · simp only [Option.map_none]
    · have l := (check_facts q).1
      have b : τ'.blind (u.seen a).tag = τ.blind (u.seen a).tag := by
        rw [(names a _ (List.getElem?_eq_getElem l)).2.1, (k.labels _ (List.getElem_mem l)).2]
      simp only [Option.map_some, blinded, b, (h.match k l j).tested (k := y) (c := c) (one := u.one) fun _ _ _ => gates a j]
  simp only [Engine.message, toward]
  congr 1
  funext a x
  split_ifs with o
  · have q : u.Holds t a x := by
      by_contra q
      unfold Engine.Sight.senders at o
      rw [if_neg q] at o
      exact notMem_empty _ o
    have z := h.match k (holds_lt (u := u) q) j
    have : (u.seen a).term A (hand w' τ' (u.seen a).tag (some j)) u.one x = (u.seen a).term A (hand w τ (u.seen a).tag (some j)) u.one x := by
      rcases x with ⟨c, x⟩ | _ | _
      exacts [z.term_plain x fun _ => gates a j, z.term_level (level_lt q.1).1 .., z.term_opened q.1]
    simp only [weighted, padding, k.pad, this]
  · rfl
end Views

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng t n k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g rid : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a}
theorem inside {t m n i : ℕ} (l : n < t) (hi : i ∈ List.range m) : n * m + i < t * m := by
  have := List.mem_range.1 hi
  have : (n + 1) * m ≤ t * m := Nat.mul_le_mul_right m l
  rw [Nat.succ_mul] at this
  omega
theorem mem_attempts (l : n < t) {y : Name} (hy : y ∈ (x.turn na ng n).attempts) : y.1 = 0 ∧ y.2 < t * na :=
  let ⟨_, hi, e⟩ := List.mem_map.1 hy; e ▸ ⟨rfl, inside l hi⟩
theorem mem_gates (l : n < t) {y : Name} (hy : y ∈ (x.turn na ng n).gates) : y.1 = 0 ∧ y.2 < t * ng :=
  let ⟨_, hi, e⟩ := List.mem_map.1 hy; e ▸ ⟨rfl, inside l hi⟩
theorem mem_turn (F : x.Turns k na ng t) (l : n < t) {y : Name} (hy : y ∈ (x.turn na ng n).attempts ++ (x.turn na ng n).gates) :
    y.1 = 0 ∧ y.2 < 2 ^ 16 := (List.mem_append.1 hy).elim (fun c => (mem_attempts l c).imp_right (·.trans_le F.sizes.2.2.2.1))
      fun c => (mem_gates l c).imp_right (·.trans_le F.sizes.2.2.2.2)
theorem nodup_block (b m : ℕ) : ((List.range m).map fun i => ((0, b + i) : Name)).Nodup :=
  List.nodup_range.map fun _ _ e => Nat.add_left_cancel (Prod.mk.inj e).2
theorem apart_blocks {m i n : ℕ} (l : i < n) : ∀ y ∈ (List.range m).map fun j => ((0, n * m + j) : Name),
    y ∉ (List.range m).map fun j => ((0, i * m + j) : Name) := fun y hy hy' => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  obtain ⟨j', hj, e⟩ := List.mem_map.1 hy'
  have := inside l hj
  have := (Prod.mk.inj e).2
  omega
theorem own_turn {k₀ : Clerk J h a.2} {y : Ideal J h} (Z : Single C x g k₀ y) (F : x.Turns k na ng t) (l : n < t) {j} (hj : j ∈ x.O \ C) :
    own (k₀.books j) (y.1.naming (x.turn na ng n)) = some (x.turn na ng n) := by
  obtain ⟨B, e, o, ho, d⟩ := Z.books j (prepares F.toLays hj)
  have back (z : Name) (hz : z ∈ (x.turn na ng n).attempts ++ (x.turn na ng n).gates) :
      item (k₀.books j) ((y.1.tag z).1, (y.1.tag z).2.val) = some z := by
    obtain ⟨b, i⟩ := z
    obtain ⟨rfl, small⟩ := mem_turn F l hz
    rw [Z.tag, ZMod.val_natCast_of_lt small]
    simp [item, byDigest, e, Option.mem_def.1 ho, d, List.findIdx?_cons]
  simp only [Setup.own, Engine.Mem.naming]
  rw [mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_left _ hz),
    mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_right _ hz)]
  rfl
theorem within_turn (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') {known points} (F : x.Turns k na ng t) (l : n < t)
    (R : Rel H C s u v) (D : Drawn J h H C cap s x v.2.1.2) :
    Within (Y := trial J h H E cap a s hid known points f) v.2.1.1 v.2.1.2.values (x.turn na ng n) := by
  obtain ⟨_, _, e⟩ := Z.batch
  obtain ⟨-, named, kp, fr, m, ω, ζ, val⟩ := D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl
  have z := F.sizes
  have att {y} (hy : y ∈ (x.turn na ng n).attempts) : ∃ i < k, y = (0, i) ∧ (batchOf x).attempts[i]? = some ((0, i), (0, i)) := by
    obtain ⟨b, i⟩ := y
    obtain ⟨rfl, hi⟩ := mem_attempts l hy
    have hi : i < k := hi.trans_le z.1.2.1
    exact ⟨i, hi, rfl, by simp [batchOf, F.attempts.1, hi]⟩
  refine ⟨⟨by simpa [Session.turn] using z.1.2.2, by simpa [Session.turn] using z.2.1.2.2, fun y hy => (mem_turn F l hy).2⟩,
    fun y hy => ?_, fun y hy => by simp [Z.reqs R, (mem_gates l hy).1], fun y hy => ?_, fun y hy => by simp [Z.reqs R, (mem_attempts l hy).1]⟩
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    simp [Z.reqs R, val, laid, grown, here, e']
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    rw [val]
    have d : (batchOf x).attempts.getD i default = ((0, i), (0, i)) := by rw [List.getD_eq_getElem?_getD, e']; rfl
    exact hot_of_wired (Y := trial J h H E cap a s hid known points f)
      (wired_laid (E := scene J h H C cap a s) (hi.trans_eq F.length.symm) d keptLaid_new).1
theorem ready_turn (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') (F : x.Turns k na ng t) (l : n < t) (R : Rel H C s u v)
    (P : Aside.Prepared C x u.1) (p : Ended C x g rid u.1) (good : AllGive (t * na) u.1) (D : Drawn J h H C cap s x v.2.1.2) :
    Ready (E := scene J h H C cap a s) (x.turn na ng n) 0 v.2.1.2 := by
  obtain ⟨_, _, e⟩ := Z.batch
  have z := F.sizes
  refine ⟨⟨card_pos.1 ((Nat.zero_le _).trans_lt (honest_online f F.toLays)), F.sets.2.2.1, fun c => (f.profile.opens _ c).1⟩,
    fun j hj' => ?_, fun j _ => by rw [(no_runs R P j).1]; rfl, fun ⟨b, i⟩ hy => ?_, fun b d => by rw [D.rest.1]; rfl⟩
  · have hj := (mem_sdiff.1 hj').1
    obtain ⟨B, hB, -, o, ho, -⟩ := p j (prepares F.toLays hj')
    obtain ⟨hold, rdy, -⟩ := (R.party j).minds.within 0 (by simp [hB])
    rw [(Z.short j).2] at hold rdy
    refine ⟨hj, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, by simpa [Session.turn] using z.1.1.ne', nodup_block ..,
      by simpa [Session.turn] using z.2.1.1.ne', nodup_block .., fun ⟨b, i⟩ hy => ?_, fun ⟨b, i⟩ hy => ?_,
      ⟨_, F.sets.2.1, fun y hy => ⟨_, by rw [(mem_turn F l hy).1, e]; rfl, rfl, rfl⟩⟩,
      fun c => by rw [(R.party j).minds.approves]; exact P.approves j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj').2⟩), nofun⟩
    · obtain ⟨rfl, hi⟩ := mem_attempts l hy
      rw [rdy]
      exact (P.ready j B hB o ho).1 i (hi.trans_le (z.1.2.1.trans_eq F.length.symm)) (good j B (by simp [hB]) o ho i hi)
    · obtain ⟨rfl, hi⟩ := mem_gates l hy
      rw [hold, (P.ready j B hB o ho).2 i (hi.trans_le z.2.1.2.1)]; rfl
  · obtain ⟨rfl, hi⟩ := mem_attempts l hy
    exact ⟨_, (D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl).1 i (hi.trans_le (z.1.2.1.trans_eq F.length.symm))⟩
end ExactSeeds.Joined.Proof.Turns
