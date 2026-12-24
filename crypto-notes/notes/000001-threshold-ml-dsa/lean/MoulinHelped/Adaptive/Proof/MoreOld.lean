import MoulinHelped.Adaptive.Proof.MoreMoves
import MoulinHelped.Adaptive.Proof.MoreOldShift
import MoulinHelped.Adaptive.Proof.MoreOldEnd
/-! # Streams, dithers and points on both sides: what the moves keep -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem old_left {x : Move G} {r : x.Reply} (old : ¬ Four x) (fit : G.Fit) (_bears : G.Bears (insert j P)) (h : Inv g P j Sx ω z n l) (neat : Neat g z)
    (go : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((r, z₁), n₁) l₁) (ok : ¬ z.Spoils z₁) (six : ∀ no k, Six P z₁ no k → Sx no k) :
    Inv g P j Sx ω z₁ n₁ l₁ ∧ Later g Sx z.w n l n₁ l₁ ∧ Pushed (insert j P) z n z₁ n₁ ∧
      ∀ c ∈ τ, Touch (onBlocks Sx) c.1 ∧ New (8 * z.w.committed.length) c.1 := move_inv old fit h neat go ok six
theorem old_twin {x : Move G} {r : x.Reply} (old : ¬ Four x) (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : Inv g P j Sx ω z n l) (neat : Neat g z)
    (go : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((r, z₁), n₁) l₁) (ok : ¬ z.Spoils z₁) (six : ∀ no k, Six P z₁ no k → Sx no k)
    (ahead : Toward g P Sx zf nf z₁ n₁ l₁) (near : Near P j ω' tot z n z' n') (early : Early P z n) (stays : Lasts P z₁ zf) :
    ∃ z₁' n₁', Goes (box G g) (moveAt ω' P x z' n') l τ ((r, z₁'), n₁') l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' ∧ ¬ z'.Spoils z₁' :=
  move_twin old goal h neat go ok six ahead near early stays
section
variable {a : OnlineRun G} {f : Outgoing G OutputShares} {x v : Vals} {L : Links G}
theorem spend_moved (k : Lot G → Lot G) : (spend a k n).2.moved = n.moved := by
  unfold spend
  cases n.moved[a.own.1]?.bind fun y => n.coins[y.k]?.map (y.k, ·) <;> rfl
theorem linked_moved : (linked a L n).2.2.moved = n.moved := by
  unfold linked
  cases L.lookup a.transcript
  exacts [spend_moved (a := a) fun v => (0, v.2.1, 0), rfl]
theorem close_rises (go : Goes (box G g) (@Sim.close G (Bad.of D) a f s n) l τ (v, n₁) l₁) (sg : Signer l) :
    n₁.moved = n.moved ∧ Signer l₁ ∧ ∀ k, Rises G k l l₁ := by
  have idle (go : Goes (box G g) (pure (0, n)) l τ (v, n₁) l₁) : n₁.moved = n.moved ∧ Signer l₁ ∧ ∀ k, Rises G k l l₁ := by
    obtain ⟨-, e, rfl⟩ := goes_pure.1 go
    cases e; exact ⟨rfl, sg, fun _ => .refl⟩
  have rest {key req σ M τ'} {F : OutputShares → Vals × Notes G} (hF : ∀ u, (F u).2.moved = n.moved)
      (go : Goes (box G g) (Sim.step key a req σ f.step M >>= fun u => pure (F u)) l τ' (v, n₁) l₁) :
      n₁.moved = n.moved ∧ Signer l₁ ∧ ∀ k, Rises G k l l₁ := by
    obtain ⟨_, _, u, l₂, -, g₁, g₂⟩ := goes_bind.1 go
    obtain ⟨-, e, rfl⟩ := goes_pure.1 g₂
    obtain ⟨s₁, up, -⟩ := goes_step (A := M) (t := a.transcript.task) (Rv := fun _ => True) (fun _ _ => rfl) g₁ sg
    exact ⟨(congrArg (·.2.moved) e).trans (hF u), s₁, fun k => up.rises le_top⟩
  unfold Sim.close at go
  dsimp only at go
  split at go
  · split at go
    · split_ifs at go
      · obtain ⟨_, _, M, l₂, -, g₁, g₂⟩ := goes_bind.1 go
        obtain ⟨rfl, -⟩ := g₁.via
        exact rest (fun _ => rfl) g₂
      · exact rest (fun _ => rfl) go
    · exact idle go
  · exact idle go
theorem Padded.rises (h : Padded g F D a f x s L n l v s₁ n₁ τ l₁) (sg : Signer l) :
    s₁.runs = s.runs ∧ n₁.moved = n.moved ∧ Signer l₁ ∧ ∀ k, Rises G k l l₁ := by
  have d : (drew a L n).2.moved = n.moved := (spend_moved _).trans linked_moved
  cases h with
  | mute => exact ⟨rfl, linked_moved, sg, fun _ => .refl⟩
  | game => exact ⟨rfl, d, sg, fun _ => .refl⟩
  | free => exact ⟨rfl, d, sg, fun _ => .refl⟩
  | last _ _ _ go => obtain ⟨e, r⟩ := close_rises go sg; exact ⟨rfl, e.trans d, r⟩
end
theorem prelude_mid (h : Mid g P j Sx ω z.w z.s n l) (neat : Neat g z) (e : prelude z t = some u) :
    (∀ b ∈ u.s.runs, Lively g Sx ω (insert j P) z.w n l b) ∧ u.a.wait = none ∧ ∃ L, owns u.s = owns z.s ++ L := by
  cases t with
  | sign c ts msg x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.join_eq_some_iff] at e
    obtain ⟨a, ha, pool, hp, e⟩ := e
    split_ifs at e
    cases e
    refine ⟨fun b hb => (List.mem_append.1 hb).elim (fun m => (h.begun (ts := ts) (msg := msg) ha hp).live b (List.mem_append_left _ m)) fun m => ?_, rfl,
      _, (List.map_append ..).trans (congrArg (· ++ _) (owns_put (b := a.left pool ts) ha rfl))⟩
    rw [List.mem_singleton.1 m]
    exact ⟨(h.live a (List.mem_of_getElem? ha)).home, fun _ hk => (nomatch hk), fun _ hk => (nomatch hk)⟩
  | reply c r x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, k, hk, rfl⟩ := e
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hk
    obtain ⟨a', ha', C, hC, -, short, -⟩ := neat.waits c k (by rw [e]; simp)
    cases ha.symm.trans ha'
    obtain ⟨C', hC', seat⟩ := neat.runs a (List.mem_of_getElem? ha)
    cases hC.symm.trans hC'
    have idle := (seat.short short).1
    have live := h.live a (List.mem_of_getElem? ha)
    exact ⟨forall_set (x := a.on r) h.live ⟨live.home, fun k hk => (nomatch idle.symm.trans hk), live.ready⟩ c, idle, [],
      (owns_put (b := a.on r) ha rfl).trans (List.append_nil _).symm⟩
/-- A move of four rounds moves no point and no record. ω₁ gives the draws after it. -/
theorem turn_left {r : t.move.Reply} (fit : G.Fit) (h : Inv g P j Sx ω z n l) (neat : Neat g z)
    (go : Goes (box G g) (moveAt ω (insert j P) t.move z n) l τ ((r, z₁), n₁) l₁)
    (same : ∀ k, shorn (ω₁ k) = shorn (ω k)) (coins : n₁.coins = (List.range z.w.tables.length).map ω₁) :
    Inv g P j Sx ω₁ z₁ n₁ l₁ ∧ Later g Sx z.w n l n₁ l₁ ∧ Pushed (insert j P) z n z₁ n₁ := by
  let _ := Bad.of (∅ : Finset (Party G))
  have st := go.steps
  suffices z₁.w = z.w ∧ n₁.moved = n.moved ∧ Signer l₁ ∧ (∀ k, Rises G k l l₁) ∧ (∀ b ∈ z₁.s.runs, Lively g Sx ω (insert j P) z.w n l b) ∧
      ∃ L, owns z₁.s = owns z.s ++ L by
    obtain ⟨ew, mv, sg, up, live, L, own⟩ := this
    have inv : Inv g P j Sx ω z₁ n l₁ := inv_of fit h st (fun q => lt_irrefl _ (ew ▸ q.1)) (ew ▸ ⟨h.mid.tasks, h.fed, sg, fun b hb =>
      (live b hb).grows (.refl _) h.fed.length List.prefix_rfl (up _) List.prefix_rfl⟩)
    have inv₁ := inv.shift same
    refine ⟨⟨inv₁.sub, inv₁.sane, ⟨ew ▸ coins, inv₁.fed.redo, inv₁.fed.zero, mv ▸ inv₁.fed.length, mv ▸ inv₁.fed.moved, mv ▸ inv₁.fed.first⟩, sg, fun b hb => ?_, inv₁.clean⟩,
      later_of (mv ▸ List.prefix_rfl) (up _), shoved_still (w := z.w) (fun no i hb => shares_append hb own) (mv ▸ List.prefix_rfl)⟩
    have L := inv₁.live b hb
    exact ⟨mv ▸ L.home, L.wait, L.ready⟩
  obtain ⟨τ₂, -, tn⟩ := goes_turn go
  clear go st
  cases tn with
  | idle => exact ⟨rfl, rfl, h.signer, fun _ => .refl, h.live, [], (List.append_nil _).symm⟩
  | @stop u e =>
    obtain ⟨live, -, L, own⟩ := prelude_mid h.mid neat e
    exact ⟨rfl, rfl, h.signer, fun _ => .refl, (called_runs g u.s u.a u.p).symm ▸ live, L, by rw [← own, owns, owns, called_runs]⟩
  | @send u f k _ v s L _ _ e hd go =>
    obtain ⟨live, idle, L, own⟩ := prelude_mid h.mid neat e
    obtain ⟨runs, mv, sg, up⟩ := (goes_pad.1 go).2.rises h.signer
    rw [called_runs] at runs
    have get : s.runs[u.c]? = some u.a := runs ▸ prelude_get e
    have la := live _ (List.mem_of_getElem? (prelude_get e))
    refine ⟨rfl, mv, sg, up, forall_set (runs ▸ live) ⟨la.home, fun k hk => (nomatch idle.symm.trans hk), la.ready⟩ _, L, ?_⟩
    rw [← own, show owns u.s = owns s by rw [owns, owns, runs]]
    exact owns_put (b := { u.a with log := (f, { sum := v }) :: u.a.log }) get rfl
theorem prelude_owns (e : prelude z t = some u) : ∀ b ∈ u.s.runs, ∃ a ∈ z.s.runs, b.party = a.party ∧ b.own = a.own := by
  cases t with
  | sign c ts msg x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.join_eq_some_iff] at e
    obtain ⟨a, ha, pool, hp, e⟩ := e
    split_ifs at e
    cases e
    have m := List.mem_of_getElem? ha
    refine fun b hb => (List.mem_append.1 hb).elim (fun q => (List.mem_or_eq_of_mem_set q).elim (fun q => ⟨b, q, rfl, rfl⟩)
      fun q => q ▸ ⟨a, m, rfl, rfl⟩) fun q => ?_
    rw [List.mem_singleton.1 q]
    exact ⟨a, m, rfl, rfl⟩
  | reply c r x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, k, hk, rfl⟩ := e
    exact fun b hb => (List.mem_or_eq_of_mem_set hb).elim (fun q => ⟨b, q, rfl, rfl⟩) fun q => q ▸ ⟨a, List.mem_of_getElem? ha, rfl, rfl⟩
theorem Padded.runs {a : OnlineRun G} {f : Outgoing G OutputShares} {x v : Vals} {L : Links G} (h : Padded g F D a f x s L n l v s₁ n₁ τ l₁) :
    s₁.runs = s.runs := by cases h <;> rfl
/-- A move of four rounds keeps the MAC keys. -/
theorem turn_macs {r : t.move.Reply} (_neat : Neat g z) (go : Goes (box G g) (moveAt ω D t.move z n) l τ ((r, z₁), n₁) l₁) (h : Macs P j tot z.w z.s) :
    Macs P j tot z₁.w z₁.s := by
  let _ := Bad.of (∅ : Finset (Party G))
  suffices z₁.w = z.w ∧ ∀ b ∈ z₁.s.runs, ∃ a ∈ z.s.runs, b.party = a.party ∧ b.own = a.own by
    obtain ⟨ew, all⟩ := this
    intro b hb
    obtain ⟨a, ha, e₁, e₂⟩ := all b hb
    rw [ew, e₁, e₂]
    exact h a ha
  obtain ⟨τ₂, -, tn⟩ := goes_turn go
  clear go
  cases tn with
  | idle => exact ⟨rfl, fun b hb => ⟨b, hb, rfl, rfl⟩⟩
  | @stop u e => exact ⟨rfl, (called_runs g u.s u.a u.p).symm ▸ prelude_owns e⟩
  | @send u f k _ v s L _ _ e hd go =>
    have runs := (goes_pad.1 go).2.runs
    rw [called_runs] at runs
    refine ⟨rfl, fun b hb => (List.mem_or_eq_of_mem_set hb).elim (fun q => prelude_owns e b (runs ▸ q)) fun q => ?_⟩
    rw [q]
    exact prelude_owns e u.a (List.mem_of_getElem? (prelude_get e))
/-- The first totals stay while some party outside P has opened no session of six rounds. -/
theorem Inv.early (h : Inv g P j (Six P z) ω z n l) : Early P z n := fun no y hy none => by
  obtain ⟨I, hI⟩ : ∃ I, z.w.committed[no]? = some I := ⟨_, List.getElem?_eq_getElem (h.fed.length ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
  have := (h.fed.first no I hI y hy).2
  simp only [none, if_false] at this
  exact sub_eq_zero.1 this.eq_zero
end MoulinHelped.Adaptive.More
