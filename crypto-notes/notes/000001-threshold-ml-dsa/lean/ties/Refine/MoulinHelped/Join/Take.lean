import Refine.MoulinHelped.Join.TakeAfter
import Refine.MoulinHelped.Join.TakeMidJoin
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.Helped.Msg
variable {G : Setup} {β γ δ : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem runC_bare (x : StepCall G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runC ch (vaultH k X ch) (bare x) b f = ((coreAt X ch x b.1 f).1, ((coreAt X ch x b.1 f).2.1, b.2), (coreAt X ch x b.1 f).2.2) :=
  rfl
theorem step_plain (l : Link G) (H : Here G) (n : ℕ) (e : ℕ) (r : Broadcast G) (p : Private G) (x : Cut G) (rL : Broadcast G)
    (κL : Here G → Run G δ) (H₀ : Here G) (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line) (he : l.runBelow = .inl e)
    (hn : l.n = n + 1) (hS : Same l H.l) (hsec : Secrets b.2.1 l H) (hnd : (l.task.partyList ++ l.task.receiverList).Nodup)
    (hnw : ¬ (n = 22 ∧ isMake H.l.task = true)) :
    ∃ named d, vaultAt k X ch (.step l r p) b f =
        ((coreAt X ch (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) 0) b.1 f).1,
          ((coreAt X ch (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) 0) b.1 f).2.1, b.2),
          (coreAt X ch (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) 0) b.1 f).2.2) ∧
      next X (Run.prog (takeMid n x rL H κL) H₀) L =
        next X (Run.prog (κL (midHere n x rL H named d H.wide)) (midHere n x rL H named d H.wide)) L := by
  obtain ⟨named, d, h1, h2⟩ := mid_plain k X ch l H n x rL
    (fun named d v => bare (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v)) κL H₀ b f L hn hS hsec hnd hnw
  refine ⟨named, d, ?_, h2⟩
  rw [vaultAt_eq, vault_step_eq, he]
  exact h1.trans (runC_bare k X ch _ b f)

def replyTail (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (r : Broadcast G) (before : List Step × List (Party G × KeyInfo))
    (said : Response G) : W G Bytes := do
  let now ← MoulinHelped.down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (MoulinMajority.fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
theorem reply_post_tail (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) :
    replyPost c t l x r bad = (MoulinHelped.down .look >>= fun before => MoulinHelped.down (.step l r ⟨fun _ => none, l.received x, bad⟩) >>= fun said =>
      replyTail c t l r before (l.deposits said)) := rfl
theorem runW_down_take (v : Vault G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinHelped.down v) w b f = ((some (vaultAt k X ch v b f).1, w), (vaultAt k X ch v b f).2.1, (vaultAt k X ch v b f).2.2) := rfl
theorem look_safe (b : GameState G × Safe G × KemState G) (f : Feed) : (vaultAt k X ch .look b f).2.1.2 = b.2 := rfl

abbrev badOf (l : Link G) (H : Here G) (x : Cut G) : Finset (Party G) := ((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset
abbrev privOf (l : Link G) (x : Cut G) (bad : Finset (Party G)) (named : List (Party G × PairStreams × PairStreams)) : Private G :=
  { (⟨fun _ => none, l.received x, bad⟩ : Private G) with named := (named.lookup ·) }
theorem linkW_n (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) :
    (linkW X l x common w s).n = l.n + 1 ∧ (linkW X l x common w s).runBelow = l.runBelow ∧ (linkW X l x common w s).task = l.task := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold linkW; rw [e]; exact ⟨rfl, rfl, rfl⟩

theorem linkW_short (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) : (linkW X l x common w s).fast = l.fast := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold linkW; rw [e]
theorem look_feed (b : GameState G × Safe G × KemState G) (f : Feed) : (vaultAt k X ch .look b f).2.2 = f := rfl
theorem step_wide (l : Link G) (e : ℕ) (r : Broadcast G) (p : Private G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (v : Sixty') (u : List Sixty') (he : l.runBelow = .inl e) (hn : l.n = 23) (hmk : isMake l.task = true) (hf : f.u = v :: u) :
    vaultAt k X ch (.step l r p) b f =
      ((coreAt X ch (.reply e r { p with named := (([] : List (Party G × PairStreams × PairStreams)).lookup ·) } (([] : List Pair).getD · 0)
          (wideW X b.2.1 v)) b.1 ⟨u, f.i⟩).1,
        ((coreAt X ch (.reply e r { p with named := (([] : List (Party G × PairStreams × PairStreams)).lookup ·) } (([] : List Pair).getD · 0)
          (wideW X b.2.1 v)) b.1 ⟨u, f.i⟩).2.1, wideSafe X b.2.1 v, b.2.2),
        (coreAt X ch (.reply e r { p with named := (([] : List (Party G × PairStreams × PairStreams)).lookup ·) } (([] : List Pair).getD · 0)
          (wideW X b.2.1 v)) b.1 ⟨u, f.i⟩).2.2) := by
  rw [vaultAt_eq, vault_step_eq, he]
  exact (mid_wide_vault k X ch l _ b f v u hn hmk hf).trans (runC_bare k X ch _ _ _)
end Refine.Helped
