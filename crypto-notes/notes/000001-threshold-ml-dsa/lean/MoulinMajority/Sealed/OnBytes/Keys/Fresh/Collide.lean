import MoulinMajority.Sealed.OnBytes.Keys.Fresh.Lines
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.CountsFront
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Opens
import MoulinMajority.Sealed.OnBytes.Tables.Games
import Common.Hops.Proof.Logged
/-! # A break of the budget or of the caps is a collision among hashes, draws and nonces -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open RealKem MoulinMajority.Threshold
variable {G : Setup} {α β : Type} {W : Wire G} {K : MoulinMajority.Kem}

def noteSvc : (x : Svc G) → x.Ans → Marks G | .wish i x, y => note i x y | _, _ => []
/-- The machines' service, with the marks of its calls. -/
def noting (K : MoulinMajority.Kem) (x : Svc G) (s : Purses G × Marks G) : Prog (Oracle G) (Oracle.Ans G) (x.Ans × Purses G × Marks G) :=
  (fun r => (r.1, r.2, noteSvc x r.1 ++ s.2)) <$> withPurses K x s.1
def begin' (K : MoulinMajority.Kem) : Prog (Oracle G) (Oracle.Ans G) (RealKem.View G × Purses G × Marks G) := do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig)); pure (view K x, (k, fun i => { seed := x i, pk := publicKeys K x }), [])
def marked (K : MoulinMajority.Kem) (G : Setup) : Game (RealKem.View G) (Svc.Ans (G := G)) Bool :=
  .on (Oracle.law G) (begin' K) (noting K) fun _ s => pure (!decide (Apart' s.2))

/-! ## The collision -/
def watched : Oracle G → Bool | .inl (.inr (.hash _)) | .inl (.inr (.draw ..)) | .inl (.inr (.nonce ..)) => true | _ => false
def valueAt : (z : Oracle G) → Oracle.Ans G z → Dig
  | .inl (.inr (.hash _)), y => y | .inl (.inr (.draw ..)), y => y | .inl (.inr (.nonce ..)), y => y | _, _ => 0
def Noted (s : Purses G × Marks G) (L : Hop.Seen (Oracle.Ans G)) : Prop := ∀ a ∈ s.2, match a.1 with
  | .inl x => ⟨.inl (.inr (.hash x)), a.2⟩ ∈ L
  | .inr (i, u) => ∃ dr, ⟨.inl (.inr (.draw (s.1.1.2 i) u)), dr⟩ ∈ L ∧ ⟨.inl (.inr (.nonce dr i (u.1 % 2 ^ 64))), a.2⟩ ∈ L
theorem Noted.grow {s s' : Purses G × Marks G} {L L'} (h : Noted s L) (e : s'.1.1 = s.1.1) (m : s'.2 = s.2) (u : L ⊆ L') : Noted s' L' := fun a ma => by
  have := h a (m ▸ ma)
  rw [e]
  split at this
  exacts [u this, let ⟨dr, x, y⟩ := this; ⟨dr, u x, u y⟩]
theorem grows (p : Prog (Oracle G) (Oracle.Ans G) α) (L : Hop.Seen (Oracle.Ans G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watched) L) :=
  Hop.leaves_serve (logger watched) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem under_log {P : α → Prop} {p : Prog (Oracle G) (Oracle.Ans G) α} (h : Leaves P p) (L : Hop.Seen (Oracle.Ans G)) :
    Leaves (fun r => P r.1 ∧ L ⊆ r.2) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact ⟨h, List.Subset.refl _⟩
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun v => leaves_imp (ih v (h v) _) fun r u => ⟨u.1, List.Subset.trans (by dsimp only; split; exacts [List.subset_cons_self .., List.Subset.refl _]) u.2⟩
theorem keeps_keys (x : Svc G) (s : Purses G) : Leaves (fun r => r.2.1 = s.1) (withPurses K x s) := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | _
  all_goals first | exact rfl | exact fun _ => rfl | exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
def costly : Svc G → Bool | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
def lit : Oracle G ⊕ Kem G → Bool | .inl z => watched z | _ => false
theorem purse_calls (i : Party G) {p : Real G α} : ∀ {n} b, Law.Calls lit p n → Law.Calls watched (p.serve (Purse.use K i) b) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun b h c m => ih c b (h c m)
  | ask x k ih =>
    intro n b h
    rcases x with z | _ | _
    exacts [⟨h.1, fun y => ih y b (h.2 y)⟩, ih _ _ (h.2 _), ih _ _ (h.2 _)]
theorem dark_list {Q γ δ : Type} {R : Q → Type} {c : Q → Bool} {f : γ → Prog Q R δ} (h : ∀ a, Law.Calls c (f a) 0) (l : List γ) : Law.Calls c (l.mapM f) 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calls_add (m := 0) (h a) fun _ => calls_add (m := 0) ih fun _ => trivial
theorem dark_key (i spare j h) : Law.Calls lit (keyOf (G := G) i spare j h) 0 := by
  cases h
  exacts [trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩]
theorem want_calls (i keys hedge) (x : Want G) : Law.Calls (fun z => watched (.inl z)) (x.real i keys hedge) (2 * (costly (.wish i (.old (fun _ => none) x))).toNat) := by
  cases x with
  | ora => exact ⟨le_rfl, fun _ => trivial⟩
  | hash | pub => exact ⟨(Bool.toNat_le _).trans one_le_two, fun _ => trivial⟩
  | nonce => exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | seeds => exact ⟨one_le_two, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩⟩
  | runKey | tag | check | expects => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | due => exact Law.calls_mono (Law.calls_map.2 (dark_list (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)) (Nat.zero_le _)
  | close =>
    refine Law.calls_mono (calls_add (m := 0) (dark_list (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ =>
      calls_add (m := 0) (dark_list (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => ?_) (Nat.zero_le _)
    dsimp only; split
    exacts [calls_add (m := 0) (dark_list (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _) fun _ => ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem wish_calls (i spare hedge) (x : Wish G) : Law.Calls lit (x.real i spare hedge) (2 * (costly (.wish i x)).toNat) := by
  cases x with
  | old κ x =>
    refine Law.calls_mono (calls_add (dark_list (fun _ => Law.calls_map.2 (dark_key ..)) _) fun l =>
      calls_via (k := 1) (want_calls i _ hedge x) fun z => ⟨(Nat.one_mul _).ge, fun _ => trivial⟩) (le_of_eq ?_)
    cases x <;> rfl
  | cts => exact ⟨one_le_two, fun _ => trivial⟩
  | send => exact ⟨one_le_two, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩⟩⟩
  | flow j h rid out =>
    exact Law.calls_mono (calls_add (m := 0) (dark_key ..) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) (Nat.zero_le _)
  | wide => exact ⟨one_le_two, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩⟩⟩⟩
theorem noting_calls (x : Svc G) (h : ¬ x.marked) (s) : Law.Calls watched (noting K x s) (2 * (costly x).toNat) := by
  refine Law.calls_map.2 ?_
  rcases x with _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ | ⟨i, x⟩
  exacts [(h rfl).elim, (h rfl).elim, (h rfl).elim, ⟨le_rfl, fun _ => trivial⟩, trivial, trivial, trivial, trivial, Law.calls_map.2 (purse_calls i _ (wish_calls ..))]
theorem marked_le {B : RealKem.View G → Served G Bool} {v : Gains} {n : ℕ} (hv : v.Bounds Svc.marked B) (few : ∀ y, Law.Calls costly (B y) n) :
    (marked K G).chance B ≤ v.collide 1 (2 * n) (1 / 2 ^ 512) := by
  refine collide_le (Oracle.law G) (begin' K) (noting K) B watched Svc.marked (fun _ s => pure (!decide (Apart' s.2))) valueAt Noted
    (fun _ _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => ?_) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ k _ x _ => ?_)
  · cases x with
    | ora | ask | more => exact fun _ => u
    | _ => cases o
  · have plain (e : ∀ y, noteSvc x y = []) : Leaves (fun r => Noted r.1.2 r.2) ((noting K x s).serve (logger watched) L) :=
      leaves_imp (under_log (P := fun r : x.Ans × Purses G × Marks G => r.2.1.1 = s.1.1 ∧ r.2.2 = s.2) (Rule.leaves_bind (keeps_keys x s.1) fun r v => by exact ⟨v, by show noteSvc x r.1 ++ s.2 = _; rw [e]; rfl⟩) L)
        fun r v => u.grow v.1.1 v.1.2 v.2
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _⟩
    any_goals exact plain fun _ => rfl
    cases x with
    | hash y => exact fun w a m => (List.mem_cons.1 m).elim (fun e => by subst e; exact .head _) fun m =>
        Noted.grow (s' := (s.1, s.2)) u rfl rfl (List.subset_cons_self ..) a m
    | nonce y => exact fun dr w a m => (List.mem_cons.1 m).elim (fun e => by subst e; exact ⟨dr, .tail _ (.head _), .head _⟩) fun m =>
        Noted.grow (s' := (s.1, s.2)) u rfl rfl (List.Subset.trans (List.subset_cons_self ..) (List.subset_cons_self ..)) a m
    | _ => exact plain fun _ => rfl
  · refine (show ¬ Apart' s.2 from by simpa using e) fun a ma b mb ab => ?_
    have ha := u a ma; have hb := u b mb
    obtain ⟨x | ⟨i, c⟩, v⟩ := a <;> obtain ⟨y | ⟨j, d⟩, v'⟩ := b <;> dsimp only at ha hb ab ⊢
    · cases A _ ha _ hb ab; rfl
    · obtain ⟨_, -, hb⟩ := hb; cases A _ ha _ hb ab
    · obtain ⟨_, -, ha⟩ := ha; cases A _ ha _ hb ab
    · obtain ⟨dr, a₁, a₂⟩ := ha; obtain ⟨dr', b₁, b₂⟩ := hb
      obtain ⟨rfl, rfl, -⟩ := Point.nonce.inj (Sum.inr.inj (Sum.inl.inj (A _ a₂ _ b₂ ab)))
      rw [(Point.draw.inj (Sum.inr.inj (Sum.inl.inj (A _ a₁ _ b₁ rfl)))).2]
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inl (.inl z))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask z => exact ⟨.ask (.inr (.inl (.inr z))) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | more z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
      rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
    rcases z with (_ | x) | _
    · cases w
    · cases x with
      | hash | draw | nonce => exact mass _
      | _ => cases w
    · cases w
  · have (p : Served G Bool) : ∀ s n m, Law.Calls costly p n → 2 * n ≤ m → Layer.Mine (Game.on (Oracle.law G) (begin' K) (noting K) fun _ s => pure (!decide (Apart' s.2)))
        Svc.marked (onSide watched) p s m := by
      induction p with
      | ret a => exact fun _ _ _ _ _ => trivial
      | draw q k ih => exact fun s n m c l b mb => ih b s n m (c b mb) l
      | ask x k ih =>
        intro s n m c l
        unfold Layer.Mine
        split
        · rename_i o
          exact fun r => ih r s n m (by have := c.2 r; rwa [show costly x = false by cases x <;> first | rfl | cases o] at this) l
        · rename_i o
          exact Law.spends_of_calls (Law.calls_mono (calls_via (k := 1) (noting_calls x o s) fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le)
            (by have := c.1; omega) fun r m' l' => ih r.1 r.2 _ m' (c.2 r.1) (by omega)
    exact this _ _ _ _ (few _) le_rfl

/-! ## The scheme -/
/-- The program with the marks of its calls. -/
def traced (i : Party G) (p : Acts G α) (L : Marks G) : Acts G (α × Marks G) := p.serve (fun x L => .ask x fun y => .ret (y, note i x y ++ L)) L
theorem traced_leaves {i : Party G} {p : Acts G α} {L P} (h : Trace (note i) p L P) : Leaves (fun r => P r.1 r.2) (traced i p L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem traced_fst (i : Party G) (p : Acts G α) : ∀ L, p = Prod.fst <$> traced i p L := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun L => congrArg (Prog.draw q) (funext fun b => ih b L)
  | ask x k ih => exact fun L => congrArg (Prog.ask x) (funext fun y => ih y _)
theorem noting_wishes (k : Keys G) (i : Party G) (p : Acts G α) : ∀ u L, (p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (noting K) ((k, u), L) =
    (fun y => (y.1.1, (k, update u i y.2), y.1.2)) <$> ((traced i p L).via (Wish.real i (fun j => k.1 (pairOf i j)) (k.2 i))).serve (Purse.use K i) (u i) := by
  induction p with
  | ret a => exact fun u L => congrArg (fun v => Prog.ret (a, (k, v), L)) (update_eq_self ..).symm
  | draw q f ih => exact fun z L => congrArg (Prog.draw q) (funext fun b => ih b z L)
  | ask x f ih =>
    intro z L
    show noting K (.wish i x) ((k, z), L) >>= _ = _ <$> Prog.serve _ (Wish.real i _ _ x >>= _) (z i)
    rw [noting, withPurses, Functor.map_map, bind_map_left, serve_bind', _root_.map_bind]
    refine congrArg _ (funext fun y => (ih y.1 _ _).trans ?_)
    simp only [update_self, update_idem]; rfl
/-- Code that asks nothing for machines. -/
def Mute : Served G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Mute (k b)
  | .ask x k => (∀ y, noteSvc x y = []) ∧ ∀ r, Mute (k r)
theorem Mute.bind {p : Served G α} {f : α → Served G β} (h : Mute p) (h' : ∀ a, Mute (f a)) : Mute (p >>= f) := by
  show Mute (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mute_opening : Mute (opening' W) := by
  have keys (l : List (Party G × Party G)) : Mute (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) := by
    induction l with
    | nil => trivial
    | cons p l ih => rw [List.mapM_cons]; exact Mute.bind ⟨fun _ => rfl, fun _ => trivial⟩ fun _ => ih.bind fun _ => trivial
  have hedges {n} (e : Fin n → Party G) : Mute (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) := by
    induction n with
    | zero => trivial
    | succ n ih => exact Mute.bind (p := .ask (.hedge (e 0)) .ret) ⟨fun _ => rfl, fun _ => trivial⟩ fun _ => (ih fun i => e i.succ).bind fun _ => trivial
  exact (keys _).bind fun _ => (hedges id).bind fun _ => trivial
theorem Mute.serve {p : Served G α} (h : Mute p) (s : Purses G) (L) : p.serve (noting K) (s, L) = (fun r => (r.1, r.2, L)) <$> p.serve (withPurses K) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b) s)
  | ask x f ih =>
    show noting K x (s, L) >>= _ = _ <$> (withPurses K x s >>= _)
    rw [noting, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => by rw [h.1]; exact ih r.1 (h.2 _) r.2)
def viewed' (x : Threshold.Move (real K W)) (s : RealKem.View G × Seats W × Purses G × Marks G) :
    Prog (Oracle G) (Oracle.Ans G) (x.Reply × RealKem.View G × Seats W × Purses G × Marks G) :=
  (fun r => (r.1, s.1, r.2)) <$> (RealKem.bare s.1 x).serve (Law.nest moving' (noting K)) s.2
theorem serve_viewed' (y : RealKem.View G) (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) (s : Seats W × Purses G × Marks G) :
    p.serve viewed' (y, s) = (fun r => (r.1, y, r.2)) <$> (p.via (RealKem.bare y)).serve (Law.nest moving' (noting K)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    show viewed' x (y, s) >>= _ = _ <$> Prog.serve _ (RealKem.bare y x >>= _) s
    rw [viewed', bind_map_left, serve_bind', _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem marked_eq (A : Threshold.Adversary (real K W) α) : (marked K G).chance (served K (fun _ _ => pure true) A) = (Game.on (Oracle.law G)
    (do let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
        pure (dressed K (publicKeys K x) (masked x) (([], ()), fun i => if i ∈ G.corrupt then some ((fun j => k.1 (pairOf i j), k.2 i), {}) else none),
          view K x, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, (k, fun i => { seed := x i, pk := publicKeys K x }), []))
    viewed' fun _ s => pure (!decide (Apart' s.2.2.2))).chance A := by
  rw [marked, chance_on, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, begin', LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun k => congrArg _ (funext fun x => ?_))
  rw [RealKem.served, world_run', Hop.play, serve_bind', mute_opening.serve, purses_opening, map_pure, pure_bind, serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left,
    serve_viewed', bind_map_left, undress_run]
  rfl
/-- The chance of a break with no copy, no repeated draw and few starts. -/
def breaks (K : MoulinMajority.Kem) (W : Wire G) (A : Threshold.Adversary (real K W) α) : ℝ :=
  (Game.on (Oracle.law G) (start'' K W) (Model.static fun c => c.T - 1 : Model (real K W)).answer
    fun _ c => pure (@decide (Unhit (RealKem.plain c).log ∧ Broken (RealKem.plain c).log) (propDecidable _))).chance A
theorem breaks_marked (A : Threshold.Adversary (real K W) α) : breaks K W A ≤ (marked K G).chance (served K (fun _ _ => pure true) A) := by
  have := countable_oracle (G := G)
  rw [breaks, marked_eq]
  refine on_le _ (fun _ c s => (RealKem.plain c).log = s.2.1.log ∧ c.state = (fun i => (((fun j => s.2.2.1.1.1 (pairOf i j), s.2.2.1.1.2 i), s.2.1.desk i), s.2.2.1.2 i)) ∧
      c.shared = s.1.1 ∧ (∀ i, c.log.Corrupt i ↔ i ∈ G.corrupt) ∧ Lines s.2.1.log s.2.1.desk s.2.2.2) (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · simp only [start'', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    refine avg_le_avg fun k _ => avg_le_avg fun H _ => avg_le_avg fun x _ => (h _ _ (view K x, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, ((k, H),
      fun i => { seed := x i, pk := publicKeys K x }), []) ⟨?_, rfl, rfl, fun i => by simp [Log.Corrupt], lines_first _⟩).trans_eq
      (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    · simp only [RealKem.plain, List.map_map]; rfl
    · simp only [dressed, masked]; split_ifs <;> rfl
  · obtain ⟨w, st, z⟩ := c
    obtain ⟨y, ⟨w', d⟩, ⟨k, u⟩, L⟩ := s
    obtain ⟨e, rfl, rfl, bad, li⟩ : (RealKem.plain ⟨w, st, z⟩).log = w' ∧ st = (fun i => (((fun j => k.1 (pairOf i j), k.2 i), d i), u i)) ∧ z = y.1 ∧
      (∀ i, w.Corrupt i ↔ i ∈ G.corrupt) ∧ Lines w' d L := e
    subst e
    cases x with
    | oracle y => rcases y with (y | y) | y <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad, li⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad, li⟩).trans_eq (avg_pure ..).symm)
    | ideal c j =>
      rw [Model.answer, viewed', RealKem.bare]
      by_cases v : ∀ i ∈ c, i ∈ G.corrupt
      · rw [if_pos v, if_pos fun i m => (bad i).2 (v i m)]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad, li⟩).trans_eq (avg_pure ..).symm)
      · rw [if_neg v, if_neg fun a => v fun i m => (bad i).1 (a i m)]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad, li⟩).trans_eq (avg_pure ..).symm)
    | step i run x =>
      have right (S : Seats W) (s : Purses G × Marks G) : viewed' (K := K) (.step i run x) (y, S, s) =
          (fun r => (r.1.1, y, r.1.2, r.2)) <$> (moving' (.step i run x) S).serve (noting K) s := by
        show _ <$> (Law.nest moving' (noting K) _ _ >>= _) = _
        rw [Law.nest, bind_map_left, _root_.map_bind]; rfl
      rw [Model.answer, right, moving']
      by_cases v : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg fun a => v ⟨a.1, a.2.2⟩, if_neg fun a => v ⟨fun b => a.1 (plain_corrupt.2 b), fun l t b => a.2 l t (plain_started.2 b)⟩]
        exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad, li⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos ⟨v.1, trivial, v.2⟩, if_pos ⟨fun b => v.1 (plain_corrupt.1 b), fun l t b => v.2 l t (plain_started.1 b)⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.serve ((real K W).link w.Corrupt i) (onOracles (_ <$> Prog.serve _ (Prog.via _ ((d i).step i W x)) _)) y.1 >>= _)) F ≤ _
      rw [serve_link, serve_map', noting_wishes]
      conv_lhs => rw [traced_fst i ((d i).step i W x) L, Hop.via_map, serve_map']
      simp only [Sessions.mean_map, Sessions.mean_bind]
      have lv : Leaves (fun r => Lines ((RealKem.plain (K := K) ⟨w, fun i => (((fun j => k.1 (pairOf i j), k.2 i), d i), u i), y.1⟩).log.add (.step i run x r.1.1.1 [])) (update d i r.1.1.2) r.1.2) (((traced i ((d i).step i W x) L).via (Wish.real i (fun j => k.1 (pairOf i j)) (k.2 i))).serve (Purse.use K i) (u i)) := by
        have := leaves_via' (traced_leaves (li.step i run x)) (Wish.real i (fun j => k.1 (pairOf i j)) (k.2 i))
        generalize Prog.via _ _ = p at this
        generalize u i = b
        induction p generalizing b with
        | ret a => exact this
        | draw q c ih => exact fun a => ih a (this a) b
        | ask z c ih => exact Rule.leaves_bind (Rule.leaves_true _) fun r _ => ih r.1 (this r.1) r.2
      refine avg_le_avg fun r m => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_, rfl, fun j => ?_, leaves_at lv r m⟩)
      · by_cases e : j = i
        · subst e; simp only [update_self]
        · simp only [update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
      · exact ⟨fun m => (bad j).1 ((List.mem_cons.1 m).resolve_left nofun), fun m => .tail _ ((bad j).2 m)⟩
  · by_cases v : Unhit (RealKem.plain c).log ∧ Broken (RealKem.plain c).log
    · have : ¬ Apart' s.2.2.2 := fun A => e.2.2.2.2.whole (e.1 ▸ v.1) A (e.1 ▸ v.2)
      rw [@decide_eq_true _ (propDecidable _) v, decide_eq_false this]; exact le_rfl
    · rw [@decide_eq_false _ (propDecidable _) v]; simp
theorem breaks_le (hG : G.Ok) {A : Threshold.Adversary (real K W) α} {M} {v : Gains} (mono : Mono v) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : breaks K W A ≤ v.collide 1 (own G M) (1 / 2 ^ 512) := by
  refine (breaks_marked A).trans ((marked_le (n := (6 * G.n + 2 ^ 10) * M) ((served_passes hG hM v).1 hv) fun y => ?_).trans (mono.collide _ _ _ ?_ (by positivity)))
  · convert (served_tame (fin := fun _ _ => pure true) hG hM y).wishes using 2 with x
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩ <;> rfl
  · unfold own; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
end MoulinMajority.Sealed.OnBytes.Keys.Fresh
