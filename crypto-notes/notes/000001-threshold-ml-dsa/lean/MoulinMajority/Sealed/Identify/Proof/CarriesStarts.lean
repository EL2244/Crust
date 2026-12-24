import MoulinMajority.Sealed.Proof.CountsGains
/-! # The starts of runs in one step of the books -/
noncomputable section
namespace MoulinMajority.Sealed.Starts
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup opening moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V} {c : Move G → Bool} {n n' e : ℕ} {d : Party G → Desk G V}

def weight (c : Move G → Bool) : Call G → ℕ := fun x => (Sum.elim (fun y => c y.1) (fun _ => false) x).toNat
/-- The code makes no marked move. -/
def Calm (c : Move G → Bool) (p : Calls G α) : Prop := Pay (weight c) p 0 fun _ => True
theorem Calm.ret {a : α} : Calm c (pure a : Calls G α) := trivial
theorem Calm.bind {p : Calls G α} {f : α → Calls G β} (h : Calm c p) (h' : ∀ a, Calm c (f a)) : Calm c (p >>= f) := Pay.bind (n := 0) (m := 0) h fun a _ => h' a
theorem Calm.map {p : Calls G α} {f : α → β} (h : Calm c p) : Calm c (f <$> p) := Pay.map f h
theorem Calm.aid (x : Aid G) : Calm c (aid x) := ⟨le_rfl, fun _ => trivial⟩
theorem Calm.cell (x : Cell G) : Calm c (cell x) := ⟨le_rfl, fun _ => trivial⟩
theorem Calm.move {x : Move G} (h : c x = false) (o) : Calm c (move x o) := ⟨by simp [weight, h], fun _ => trivial⟩
theorem Calm.each {k : ℕ} {f : Fin k → Calls G α} (h : ∀ j, Calm c (f j)) : Calm c (Common.each k f) := (Pay.each h).up (by simp)
theorem Calm.mapM {f : γ → Calls G α} (l : List γ) (h : ∀ j, Calm c (f j)) : Calm c (l.mapM f) := (Pay.mapM l fun j _ => h j).mono (by simp) fun _ _ => trivial
section
variable {b : Books D} {i j : Party G}
theorem calm_mark (l v) : Calm c (b.mark l i j v) := by unfold Books.mark; split_ifs <;> exact .cell _
theorem calm_echo (v y) : Calm c (b.echo i j v y) := by unfold Books.echo; split_ifs <;> exact .cell _
theorem calm_runKey (rid) : Calm c (b.runKey i j rid) := by unfold Books.runKey; split_ifs; exacts [.cell _, .aid _, .ret]
theorem calm_sum (l v s) : Calm c (b.sum l v s i) := .map (.mapM _ fun _ => calm_mark ..)
theorem calm_pad (l v s) : Calm c (b.pad l v s i) := .bind (calm_sum ..) fun y => by cases b.pads.lookup (l, y, v, i); exacts [.cell _, .ret]
end
/-- A step on the books keeps the machines d and makes at most n marked moves. -/
structure Costs (c : Move G → Bool) (d : Party G → Desk G V) (p : Act D α) (n : ℕ) : Prop where
  out : ∀ b : Books D, b.desk = d → Pay (weight c) (p.run b) n fun r => r.2.desk = d
theorem Costs.up {p : Act D α} (h : Costs c d p n) (l : n ≤ n') : Costs c d p n' := ⟨fun b hb => (h.1 b hb).up l⟩
theorem Costs.ret {a : α} : Costs (D := D) c d (pure a) n := ⟨fun _ hb => hb⟩
theorem Costs.then {p : Act D α} {f : α → Act D β} (h : Costs c d p n) (h' : ∀ a, Costs c d (f a) n') : Costs c d (p >>= f) (n + n') :=
  ⟨fun b hb => Pay.bind (h.1 b hb) fun r hr => (h' r.1).1 r.2 hr⟩
theorem Costs.bind {p : Act D α} {f : α → Act D β} (h : Costs c d p 0) (h' : ∀ a, Costs c d (f a) n) : Costs c d (p >>= f) n := (h.then h').up (by omega)
theorem Costs.map {p : Act D α} (f : α → β) (h : Costs c d p n) : Costs c d (f <$> p) n := ⟨fun b hb => Pay.bind (m := 0) (h.1 b hb) fun _ hr => .ret hr⟩
theorem Costs.pay {p : Calls G α} (h : Pay (weight c) p n fun _ => True) : Costs (D := D) c d (liftM p) n := ⟨fun _ hb => Pay.bind (m := 0) h fun _ _ => .ret hb⟩
theorem Costs.lift {p : Calls G α} (h : Calm c p) : Costs (D := D) c d (liftM p) 0 := .pay h
theorem Costs.get {f : Books D → Act D β} (h : ∀ b, b.desk = d → Costs c d (f b) n) : Costs c d (get >>= f) n := ⟨fun b hb => (h b hb).1 b hb⟩
theorem Costs.set {b : Books D} (h : b.desk = d) : Costs c d (set b : Act D PUnit) n := ⟨fun _ _ => h⟩
theorem Costs.modify {f : Books D → Books D} (h : ∀ b, (f b).desk = b.desk) : Costs c d (modify f : Act D PUnit) n := ⟨fun b hb => (h b).trans hb⟩
theorem Costs.mapM (l : List γ) {k} (hk : l.length ≤ k) {f : γ → Calls G β} (h : ∀ j, Pay (weight c) (f j) n fun _ => True) :
    Costs (D := D) c d (l.mapM fun j => liftM (f j)) (k * n) := by
  induction l generalizing k with
  | nil => exact .ret
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.mapM_cons]
    exact Costs.up (n := n + (k * n + 0)) (Costs.then (.pay (h a)) fun y => Costs.then (ih (by simpa using hk)) fun _ => .ret) (by rw [Nat.succ_mul]; omega)
theorem Costs.all (l : List γ) {f : γ → Calls G β} (h : ∀ j, Calm c (f j)) : Costs (D := D) c d (l.mapM fun j => liftM (f j)) 0 := (Costs.mapM l le_rfl h).up (by simp)
theorem Costs.loop (l : List γ) {f : γ → β → Act D (ForInStep β)} (h : ∀ j s, Costs c d (f j s) 0) (s) : Costs c d (forIn l s f) 0 := by
  induction l generalizing s with
  | nil => exact .ret
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Costs.bind (h a s) fun y => ?_
    cases y with
    | done => exact .ret
    | yield y => exact ih y

/-- Only starts are marked, and a start of a batch weighs at most e. -/
structure Marks (c : Move G → Bool) (e : ℕ) : Prop where
  (look : c .look = false) (reply : ∀ k r p, c (.reply k r p) = false) (abort : ∀ k, c (.abort k) = false) (online : ∀ x, c (.online x) = false)
  start : ∀ j S key K, (c (.start j (.batch S key K))).toNat ≤ e
variable (h : Marks c e) {i j : Party G}
theorem costs_tagged (v s y) : Costs (D := D) c d (tagged i v s y) 0 := by
  refine Costs.get fun b hb => ?_
  split
  · exact Costs.bind (.lift (.each fun _ => calm_echo ..)) fun _ => Costs.bind (.set (by exact hb)) fun _ => .ret
  · exact Costs.bind .ret fun _ => Costs.bind (.set (by exact hb)) fun _ => .ret
theorem costs_marking (l v s last x) : Costs (D := D) c d (marking i l v s last x) 0 := by
  have tail (give : List Mark) : Costs (D := D) c d (do
      let b ← get
      let hashes ← if last then (others s i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
      pure (give, hashes)) 0 := by
    refine Costs.get fun b _ => ?_
    split
    swap; · exact .ret
    refine Costs.bind (.all _ fun j => ?_) fun _ => .ret
    split_ifs
    exacts [.cell _, .bind (calm_mark ..) fun _ => .cell _]
  refine Costs.get fun b hb => Costs.bind (.all _ fun _ => calm_mark ..) fun give => ?_
  dsimp only; split
  · exact Costs.bind (.set (by exact hb)) fun _ => tail give
  · exact tail give
theorem costs_opening (l v s y) : Costs (D := D) c d (opening l v s j y) 0 :=
  Costs.get fun _ hb => Costs.bind (.lift (calm_sum ..)) fun _ => Costs.bind (.lift (.cell _)) fun _ => .set (by exact hb)
theorem costs_shownBy (a) : Costs (D := D) c d (shownBy j a) 0 := by
  refine Costs.get fun b _ => Costs.bind (.all _ fun k => ?_) fun _ => Costs.bind (.all _ fun _ => calm_runKey _) fun _ => .ret
  split_ifs
  exacts [.aid _, .ret]
include h
theorem calm_late : Calm c (lateRuns (G := G)) := .map (.move (h.online _) _)
theorem costs_message (x) : Costs (D := D) c d (message j x) 0 := by
  refine Costs.get fun b hb => ?_
  dsimp only; split
  · refine Costs.bind (.lift ?_) fun _ => .ret
    split_ifs
    exacts [.map (.each fun _ => .map (.aid _)), .ret]
  · split
    · exact Costs.map _ (.lift (.move (h.online _) _))
    · exact Costs.bind (.lift (.aid _)) fun _ => Costs.bind (.lift (.bind (calm_late h) fun _ => .bind (.move (h.reply ..) _) fun _ => .bind (calm_late h) fun _ => .ret)) fun _ =>
        Costs.bind (.modify fun _ => rfl) fun _ => .ret
  · exact .ret
theorem costs_plain (x) : Costs (D := D) c d (plain j x) 0 := by
  refine Costs.bind (costs_message h x) fun y => Costs.bind (costs_tagged ..) fun _ => Costs.bind (.lift (.each fun k => ?_)) fun _ => .ret
  split
  exacts [.bind (.aid _) fun _ => .aid _, .aid _, .ret]
theorem costs_sealing (x) : Costs (D := D) c d (sealing i x) 0 := by
  refine Costs.get fun _ _ => Costs.bind (costs_marking ..) fun y => ?_
  dsimp only; split
  swap; · exact Costs.get fun _ _ => .ret
  refine Costs.get fun b hb => ?_
  have tail (body : Bytes) : Costs (D := D) c d (do
      modify fun b => { b with sent := ((x.1.th, i), body) :: b.sent }
      pure (Word.sealed (G := G) (y.1, y.2, ((← get).sent.lookup (x.1.th, i)).getD []))) 0 :=
    Costs.bind (.modify fun _ => rfl) fun _ => Costs.get fun _ _ => .ret
  split
  · exact Costs.bind (Costs.loop _ (fun j _ => Costs.bind (costs_plain h _) fun _ => Costs.bind (costs_opening ..) fun _ => .ret) _) fun _ =>
      Costs.bind (costs_plain h _) fun _ => Costs.get fun _ _ => Costs.bind (.lift (calm_pad ..)) fun _ => tail _
  · exact Costs.bind (.map _ (.lift (.cell _))) fun _ => tail _
theorem costs_ending (rid) : Costs (D := D) c d (ending rid j) 0 := by
  refine Costs.get fun b _ => ?_
  split
  swap; · exact .ret
  refine Costs.bind (.lift (.move (h.abort _) _)) fun y => ?_
  split
  swap; · exact .ret
  refine Costs.bind (.lift (.each fun _ => .bind (.aid _) fun _ => .aid _)) fun _ => Costs.bind (.lift ?_) fun _ => .modify fun _ => rfl
  cases Option.filter _ _
  exacts [.ret, .each fun _ => .aid _]
theorem costs_stopping (a) : Costs (D := D) c d (stopping i a) 0 := by
  refine Costs.get fun _ _ => Costs.bind (costs_marking ..) fun y => Costs.get fun b hb => ?_
  have tail : Costs (D := D) c d (do
      let m ← shownBy i a
      pure (Word.sealed (G := G) (y.1, y.2, under (← (← get).pad .failed a.rid a.t.parties i) (List.replicate 48 0 ++ m)))) 0 :=
    Costs.bind (costs_shownBy _) fun _ => Costs.get fun _ _ => Costs.bind (.lift (calm_pad ..)) fun _ => .ret
  split
  · split
    swap; · exact tail
    exact Costs.bind (Costs.loop _ (fun j _ => Costs.bind (costs_ending h _) fun _ => .ret) _) fun _ =>
      Costs.bind (Costs.loop _ (fun j _ => Costs.bind (costs_shownBy _) fun _ => Costs.bind (costs_opening ..) fun _ => .ret) _) fun _ => tail
  · exact Costs.bind (.all _ fun _ => .aid _) fun _ => Costs.bind (.lift (.cell _)) fun _ => .ret
theorem costs_beginning (a v r) : Costs (D := D) c d (beginning a v r) 0 := by
  refine Costs.bind (Costs.loop _ (fun j _ => Costs.get fun b _ => ?_) _) fun _ => .ret
  split
  swap; · exact .ret
  split
  swap; · exact .ret
  rename_i k _
  have tail : Costs (D := D) c d (do
      let n ← (do let n ← lateRuns; let _ ← move (.online (.sign k r.1 r.2)); pure n : Calls G _)
      modify fun b => { b with phases := ((v, j), n) :: b.phases }
      pure (ForInStep.yield PUnit.unit)) 0 :=
    Costs.bind (.lift (.bind (calm_late h) fun _ => .bind (.move (h.online _) _) fun _ => .ret)) fun _ => Costs.bind (.modify fun _ => rfl) fun _ => .ret
  split
  · exact Costs.bind (.lift (.move (h.online _) _)) fun _ => Costs.bind (.modify fun _ => rfl) fun _ => tail
  · exact tail
theorem costs_speaking (a k x) : Costs (D := D) c d (speaking i a k x) 0 := by
  unfold speaking; split
  swap; · exact .ret
  rename_i run _
  have tail : Costs (D := D) c d (do
      let b ← get
      let y ← (b.said.lookup ((a.phase k).2, i)).elim (bodyOf <$> (move (.online (.next ((b.phases.lookup ((a.phase k).1, i)).getD 0) x.1 ⟨fun _ => none, x.2, ∅⟩)) : Calls G _)) pure
      pure (Word.clear y (← tagged i (a.phase k).2 (run.log.head?.elim ∅ (·.1.echo)) y))) 0 := by
    refine Costs.get fun b _ => Costs.bind ?_ fun _ => Costs.bind (costs_tagged ..) fun _ => .ret
    cases b.said.lookup ((a.phase k).2, i)
    exacts [.map _ (.lift (.move (h.online _) _)), .ret]
  refine Costs.get fun b _ => ?_
  split
  exacts [Costs.bind (costs_beginning h ..) fun _ => tail, tail]
/-- The task passed its tests and is a batch. -/
def Batched (t : Task G) : Prop := t.Ok ∧ ∃ S key K, t = .batch S key K
theorem costs_dealing (hG : G.Ok) {a : Proc G} (ha : Batched a.t) : Costs (D := D) c d (dealing i a) (min G.n 128 * e) := by
  have tail : Costs (D := D) c d (do
      let b ← get
      let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
      match b.dealt.lookup (a.rid, i), root i with
      | none, .inl no => do
        let named ← (each G.n fun j => if j ∈ G.corrupt then do
          let k ← b.runKey i j a.rid; pure (some (← cell (.base (.streams k i j)), ← cell (.base (.streams k j i)))) else pure none : Calls G _)
        let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
        modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders, none, false, none⟩) :: b.base }
      | _, _ => pure ()
      let y := ((← get).dealt.lookup (a.rid, i)).getD {}
      let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
      let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
        else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
      pure (Word.deal y u v)) 0 := by
    refine Costs.get fun b hb => ?_
    have last : Costs (D := D) c d (do
        let y := ((← get).dealt.lookup (a.rid, i)).getD {}
        let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
        let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
          else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
        pure (Word.deal y u v)) 0 := by
      refine Costs.get fun _ _ => Costs.bind (.all _ fun _ => .aid _) fun _ => Costs.bind (.all _ fun j => ?_) fun _ => .ret
      split_ifs
      exacts [.bind (calm_runKey _) fun _ => .cell _, .aid _]
    dsimp only; split
    swap; · exact last
    refine Costs.bind (.lift (.each fun j => ?_)) fun _ => Costs.bind (.lift (.move (h.reply ..) _)) fun _ => Costs.bind (.modify fun _ => rfl) fun _ => last
    split_ifs
    exacts [.bind (calm_runKey _) fun _ => .bind (.cell _) fun _ => .bind (.cell _) fun _ => .ret, .ret]
  refine Costs.get fun b hb => ?_
  split
  swap; · exact tail.up (Nat.zero_le _)
  have few : (honest a.t.parties).length ≤ min G.n 128 :=
    (honest_le _).trans (le_min ((card_le_univ _).trans_eq (Fintype.card_fin _)) (parties_le hG ha.1))
  have one (j) : Pay (weight c) (move (.start j a.t)) e fun _ => True := by
    obtain ⟨-, S, key, K, ht⟩ := ha
    exact ⟨by rw [ht]; exact h.start .., fun _ => trivial⟩
  exact Costs.up (n := min G.n 128 * (0 + (e + (0 + 0))) + 0) (Costs.then (.mapM _ few fun j => Pay.bind (Calm.move h.look _) fun _ _ => Pay.bind (one j) fun _ _ =>
    Pay.bind (Calm.move h.look _) fun _ _ => .ret trivial) fun _ => Costs.bind (.modify fun _ => rfl) fun _ => tail) (by simp)
theorem costs_truly (hG : G.Ok) {a a' : Proc G} (ha : Batched a'.t) (x : Input G V) (w) : Costs (D := D) c d (truly i a a' x w) (min G.n 128 * e) := by
  unfold truly; split
  · exact Costs.up (n := min G.n 128 * e + 0) (Costs.then (costs_dealing h hG ha) fun _ => Costs.bind (.modify fun _ => rfl) fun _ => .ret) le_rfl
  · exact (costs_sealing h _).up (Nat.zero_le _)
  · exact (costs_stopping h _).up (Nat.zero_le _)
  · exact (Costs.map _ (costs_tagged ..)).up (Nat.zero_le _)
  · exact (costs_speaking h ..).up (Nat.zero_le _)
  · exact .ret
/-- Each process is fit and holds a batch. -/
def Kept (q : Desk G V) : Prop := ∀ p, ∀ a ∈ q.procs p, a.Fit ∧ Batched a.t
omit h in
theorem desk_kept (hG : G.Ok) {q : Desk G V} (hq : Kept q) (i l x) : Pay (fun _ => 0) (q.step i D l x) 0 fun y => Kept y.2 := by
  have r : Rates (G := G) (fun _ => 0) 0 0 0 0 0 0 0 0 0 0 := by constructor <;> intros <;> exact le_rfl
  have put {p y} (hy : ∀ a ∈ y, a.Fit ∧ Batched a.t) : Kept { q with procs := update q.procs p y } := fun p' a m => by
    by_cases e : p' = p
    · subst e; simp only [update_self] at m; exact hy a m
    · simp only [update_of_ne e] at m; exact hq p' a m
  rcases x with x | ⟨p', τ, z⟩ | ⟨p', p''⟩ | ⟨p', z⟩
  · cases x <;> exact .ret hq
  · rw [Desk.step]; split_ifs with v
    swap; · exact .ret hq
    refine Pay.map _ ((Pay.free _).mono le_rfl fun _ _ => put fun a m => ?_)
    cases m
    refine ⟨⟨v.2.1, nofun⟩, v.2.1, ?_⟩
    have := v.2.2.1
    rcases τ with _ | ⟨S, key, K⟩ | _
    exacts [(nomatch this), ⟨_, _, _, rfl⟩, (nomatch this)]
  · rw [Desk.step]; refine .ret ?_; dsimp only; split_ifs
    exacts [put fun a m => hq _ a m, hq]
  · rw [Desk.step]; split
    swap; · exact .ret hq
    rename_i b e
    refine Pay.bind (n := 0) (m := 0) ((pay_take r hG (hq _ _ e).1 ..).up (by simp [rate])) fun y hy => ?_
    rcases y with _ | ⟨y, b'⟩
    · exact .ret hq
    obtain ⟨f, v, -⟩ := hy _ rfl
    exact .ret (put fun a m => by cases m; exact ⟨f, v ▸ (hq _ _ e).2⟩)
omit h in
theorem mended_kept {b : Books D} (hb : Kept (b.desk i)) : Kept (mendedDesk b i) := fun p a v => by
  obtain ⟨a₀, v₀, rfl⟩ := Option.map_eq_some_iff.1 v
  obtain ⟨f, k⟩ := hb p a₀ v₀
  refine ⟨⟨f.1, fun j y w => ?_⟩, k⟩
  obtain ⟨y₀, w₀, rfl⟩ := Option.map_eq_some_iff.1 w
  exact f.2 j y₀ w₀
theorem calm_mock (b : Books D) (y : Want G) : Calm c (b.mock i y) := by
  cases y with
  | ora z => exact .move (h.online _) _
  | hash => exact .cell _
  | nonce => exact .cell _
  | check => rw [Books.mock]; split_ifs; exacts [.map (calm_echo ..), .ret]
  | due => rw [Books.mock]; split_ifs; exacts [.map (calm_sum ..), .ret]
  | expects => rw [Books.mock]; split_ifs; exacts [.map (calm_mark ..), .ret]
  | pub x => cases x <;> first | exact .ret | exact .cell _
  | _ => exact .ret
theorem pay_front (hG : G.Ok) (x) {b : Books D} (hb : ∀ i, Kept (b.desk i)) :
    Pay (weight c) (front x b) (if x.isOracle then 0 else min G.n 128 * e) fun r => ∀ i, Kept (r.2.desk i) := by
  cases x with
  | oracle z => exact pay_oracle z b (P := fun b => ∀ i, Kept (b.desk i)) hb (fun z => by simp [weight, h.online]) (fun _ => le_rfl) fun _ _ => le_rfl
  | corrupt => exact .ret hb
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [front]; split_ifs with v w
    · cases w
    swap; · exact .ret hb
    · rw [stepping_run]
      have sh : Pay (weight c) (shadow b i x) 0 fun y => Kept y.2 := (desk_kept (D := D) hG (mended_kept (hb i)) i _ x).via (calm_mock (i := i) h b)
      refine Pay.map _ (Pay.up (n := 0 + min G.n 128 * e) (Pay.bind sh fun y hy => ?_) (by omega))
      have all (j) : Kept (update b.desk i y.2 j) := by
        by_cases w : j = i
        · subst w; rwa [update_self]
        · rw [update_of_ne w]; exact hb j
      refine Pay.mono (Costs.out (c := c) (d := update b.desk i y.2) (n := min G.n 128 * e) ?_ _ rfl) le_rfl fun r u j => u ▸ all j
      unfold afterShadow; split
      swap; · exact .ret
      split
      swap; · exact .ret
      rename_i a a' _ v'
      exact .map _ (costs_truly h hG (hy _ a' v').2 ..)
    · exact .ret hb
theorem pay_first (hD : Law.Calls c D.driver n) : Pay (weight c) (first D) n fun r => ∀ i, Kept (r.2.desk i) :=
  Pay.up (n := n + (0 + (_ * 0 + (0 + 0)))) (Pay.bind ((pay_driver hD).via fun x => .ask (Sum.inl (x, none)) id le_rfl fun _ => trivial) fun _ _ =>
    Pay.bind (Calm.move (h.online .look) _) fun _ _ => Pay.bind (.mapM _ fun _ _ => .map _ fun _ _ => trivial) fun _ _ =>
    Pay.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => .ret fun _ _ _ v => by cases v) (by omega)
omit h in
theorem calls_aside {Q Z : Type} {R : Q → Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) {c : Q → Bool} {p : Prog (Q ⊕ Z) (Two R W) α} {n}
    (u : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  have v : Pay (fun x => (onBelow c x).toNat) p n fun _ => True := by simpa using Pay.ofCalls (k := 1) u fun _ => by simp
  refine Law.calls_map.2 (Pay.calls (v.serve (w' := fun x => (c x).toNat) (fun x T => ?_) _))
  rcases x with x | z
  · exact .ask x _ le_rfl fun _ => trivial
  · rw [Common.keeps]; cases T z
    exacts [fun _ _ => trivial, trivial]
theorem unlayer_marked (hG : G.Ok) {pick : Pick D α β} {A : Threshold.Adversary (layered D) α} {M} (hD : Law.Calls c D.driver n) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Law.Calls c ((unlayerBy D pick).run A ()) (n + min G.n 128 * e * M) := by
  refine calls_aside _ (Pay.calls (P := fun _ => True) (Pay.up (Pay.play (o := Threshold.Move.isOracle) (Inv := fun s : Books D × Shelf G => ∀ i, Kept (s.1.desk i))
    (a := n) (k := min G.n 128 * e) (j := 0) (z := 0) (q := 0) (first := (unlayerBy D pick).first ()) (host := (unlayerBy D pick).host) (last := (unlayerBy D pick).last)
    (.map _ (pay_route c (pay_first h hD) _)) (fun x s hs => .map _ (pay_route c (pay_front h hG x hs) _))
    (fun y s _ => .map _ (pay_route c (P := fun _ => True) (Pay.bind (m := 0) (Calm.move (h.online .look) _) fun _ _ => .ret trivial) _)) hM (.inl rfl)) (by omega)))
end MoulinMajority.Sealed.Starts
