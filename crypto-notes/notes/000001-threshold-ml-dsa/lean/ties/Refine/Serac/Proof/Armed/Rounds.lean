import Refine.Serac.Proof.Armed.Signing
/-! # Advance, resume, begin and round -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

def kitStep (n : ℕ) (b : Board) (x : Live) (m : List Bytes) : Board × Live × List Bytes := if x.sent = n then b.nameKit x m else (b, x, m)
def spendStep (n : ℕ) (b : Board) (x : Live) : Board × Live := if x.sent ≤ n + 1 then b.spend x.of.names[x.sent % (n + 1)]! x else (b, x)
def lookStep (c : Coordinator) (M : Bytes × Bytes) (b : Board) (x : Live) (m : List Bytes) : Board :=
  { (if x.sent ≤ stages c.group.profile then b.look c M m else (b, m)).1 with current := some x }
theorem advance_eq (M : Bytes × Bytes) (x : Live) : ∃ m, (b.advance c M x).2 =
    let r := kitStep (stages c.group.profile) (b.closed c).2 { x with sums := [], sent := x.sent + 1 } m
    let s := spendStep (stages c.group.profile) r.1 r.2.1
    lookStep c M s.1 s.2 r.2.2 := ⟨_, rfl⟩

theorem kitStep_spec (hn : b.kits.Nodup) (n : ℕ) (x : Live) (m : List Bytes) : ∃ P y k d g κ' m', kitStep n b x m =
    ({ b with pools := P, lastKit := y, counts := k }, { x with d, pool := g, kit := κ' }, m') ∧ Less P b.pools ∧
    if x.sent = n ∧ b.source x ≠ none then ∃ s ∈ b.pools, ∃ κ ∈ s.free, (s.id, κ.1) ∉ kitsOf P ∧
      (∀ h ∈ itemOf b.items x.of.names[0]!, ∀ g ∈ h.pool, s.id = g) ∧ d = withKit x.d (s.id, κ.1) ∧ g = s.id ∧ κ' = κ.2
    else κ' = x.kit := by
  unfold kitStep
  by_cases h : x.sent = n ∧ b.source x ≠ none
  · obtain ⟨P, k, s, κ, m', e, less, ms, mκ, gone, named⟩ := nameKit_spec hn x m h.2
    exact ⟨_, _, _, _, _, _, _, by rw [if_pos h.1, e], less, by rw [if_pos h]; exact ⟨s, ms, κ, mκ, gone, named, rfl, rfl, rfl⟩⟩
  · refine ⟨b.pools, b.lastKit, b.counts, x.d, x.pool, x.kit, m, ?_, .rfl, by rw [if_neg h]⟩
    split
    · exact nameKit_none (by tauto) m
    · rfl

/-- The board and the attempt before the attempt ahead starts. -/
theorem advance_parts {x : Live} (T : Tracked c { b with current := some x }) (M : Bytes × Bytes) : ∃ (b' : Board) (x' : Live) (m : List Bytes),
    (b.advance c M x).2 = lookStep c M b' x' m ∧
    x'.of = x.of ∧ x'.sent = x.sent + 1 ∧ (b'.ready = b.ready ∧ b'.ahead = b.ahead ∧ b'.work = b.work) ∧ Less b'.pools b.pools ∧
    (if x.sent + 1 = stages c.group.profile ∧ b.source x ≠ none then ∃ s ∈ b.pools, ∃ κ ∈ s.free, (s.id, κ.1) ∉ b'.kits ∧
      (∀ h ∈ itemOf b.items x.of.names[0]!, ∀ g ∈ h.pool, s.id = g) ∧ x'.d = withKit x.d (s.id, κ.1) ∧ x'.pool = s.id ∧ x'.kit = κ.2
      else x'.kit = x.kit) ∧
    if x.sent ≤ stages c.group.profile then ∃ k ∈ b.items, k.id = x.of.names[(x.sent + 1) % (stages c.group.profile + 1)]! ∧
      k.part = (x.sent + 1) % (stages c.group.profile + 1) ∧ k.state = .bound x.of.key ∧ x'.nonce = k.sums ∧
      b'.spent = b.spent ++ (if 0 < k.part then [k.id] else []) ∧ b'.ids.Nodup ∧ ∀ h, h ∈ b'.items ↔ h ∈ b.items ∧ h.id ≠ k.id
    else b'.items = b.items ∧ x'.nonce = x.nonce := by
  obtain ⟨m, e⟩ := advance_eq (c := c) (b := b) M x
  obtain ⟨P, y, k, d, g, κ, m', e₂, less, kit⟩ := kitStep_spec (b := (b.closed c).2) T.apart.2.1 (stages c.group.profile)
    { x with sums := [], sent := x.sent + 1 } m
  rw [e, e₂]
  have finds := T.finds
  clear e e₂
  generalize stages c.group.profile = n at finds kit ⊢
  unfold spendStep
  by_cases hs : x.sent ≤ n
  · have fp : (x.of, x.sent) ∈ ({ b with current := some x } : Board).pending := mem_pending.2 (.inr ⟨x, by simp [Board.flights], rfl⟩)
    obtain ⟨h, mh, ih, ph, sh⟩ := finds _ fp ((x.sent + 1) % (n + 1)) (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) (by
      dsimp only
      split
      · omega
      · rename_i z
        have : x.sent ≠ n := fun e => z (by rw [e, Nat.mod_self])
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨l, e₃, nd, w⟩ := spend_spec { (b.closed c).2 with pools := P, lastKit := y, counts := k } T.apart.1
      { x with sums := [], sent := x.sent + 1, d, pool := g, kit := κ } mh
    dsimp only at ih ⊢
    rw [if_pos (by omega), ← ih, e₃]
    refine ⟨_, _, _, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, less, kit, ?_⟩
    rw [if_pos hs]
    exact ⟨h, mh, rfl, ph, sh, rfl, rfl, nd, w⟩
  · dsimp only
    rw [if_neg (by omega)]
    exact ⟨_, _, _, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, less, kit, by rw [if_neg hs]; exact ⟨rfl, rfl⟩⟩

theorem looked (M : Bytes × Bytes) (m : List Bytes) (x : Live) : (lookStep c M b x m).items = b.items ∧
    (lookStep c M b x m).pools = b.pools ∧ (lookStep c M b x m).spent = b.spent ∧ (lookStep c M b x m).current = some x := by
  unfold lookStep
  split
  · exact ⟨(look_frame M m).1, (look_frame M m).2.1, (look_frame M m).2.2, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem advance_spec (hn : 1 ≤ stages c.group.profile) {x : Live} (T : Tracked c { b with current := some x }) (M : Bytes × Bytes)
    (hk : c.group.profile.kind = .First → x.sent + 1 = stages c.group.profile → b.source x ≠ none) : Goes c b (b.advance c M x).2 := by
  obtain ⟨b', x', m, e, of, sent, same, less, kit, item⟩ := advance_parts T M
  have old := fun k => loaded T k x (by simp [Board.flights])
  have F : Goes c b { b' with current := some x' } := by
    refine step_spec T of sent ?_ ?_ ?_ less ⟨same.1, rfl, same.2⟩ fun k y my => ?_
    · split at item
      · obtain ⟨_, -, -, -, -, -, -, nd, -⟩ := item; exact nd
      · simpa only [Board.ids, item.1] using T.apart.1
    · split at item
      · obtain ⟨_, -, -, -, -, -, -, -, w⟩ := item; exact fun h m => ((w h).1 m).1
      · exact fun h m => item.1 ▸ m
    · split at item
      · obtain ⟨k, mk, -, pk, sk, -, -, -, w⟩ := item
        refine fun h m d => (w h).2 ⟨m, fun i => ?_⟩
        obtain rfl := same_of_id T.apart.1 m mk i
        tauto
      · exact fun h m _ => item.1 ▸ m
    · obtain rfl := List.mem_singleton.1 my
      refine ⟨fun s => ?_, fun s => ?_⟩
      · split at kit
        · obtain ⟨t, mt, κ, mκ, -, -, -, -, e⟩ := kit
          exact e ▸ ((T.sums k).pools t mt).2 κ mκ
        · rename_i z
          exact kit ▸ (old k).1 (by by_contra u; exact z ⟨by omega, hk k (by omega)⟩)
      · split at item
        · obtain ⟨h, mh, -, ph, -, e, -⟩ := item
          exact e ▸ (T.sums k).nonces h mh (by rw [ph, show x.sent = stages c.group.profile by omega, Nat.mod_self])
        · exact item.2 ▸ (old k).2 (by omega)
  rw [e]
  have fr := looked (c := c) (b := b') M m x'
  refine ⟨?_, by simpa only [Board.ids, fr.1] using F.2.1, by simpa only [Board.kits, fr.2.1] using F.2.2⟩
  unfold lookStep
  split
  · exact look_spec hn F.1 M m
  · exact F.1

theorem promote_spec (T : Tracked c b) : Goes c b b.promote := by
  unfold Board.promote
  split
  · rename_i h
    refine fewer T rfl rfl ?_ ((loaded T).sub fun g m => ?_) fun w h => ⟨w, h, rfl⟩
    · simp [Board.pending, Board.flights, Board.tried, h.1, List.Subperm.refl]
    · simpa [Board.flights, Board.tried, h.1] using m
  · exact refl T

/-- After settle, an attempt of the first kind before its last stage has a kit to draw. -/
theorem settle_spec (T : Tracked c b) : Goes c b (b.settle c).2 ∧ (b.settle c).2.message = b.message ∧ ((b.settle c).1 = false →
    ∀ x ∈ (b.settle c).2.current, x.sent + 1 = stages c.group.profile → (b.settle c).2.source x ≠ none) := by
  have P := promote_spec T
  have m : b.promote.message = b.message := by unfold Board.promote; split <;> rfl
  unfold Board.settle
  dsimp only
  split
  · rename_i e
    exact ⟨P, m, fun _ x hx s u => by simpa [s, u] using Option.filter_eq_none_iff.1 e x hx⟩
  · rename_i x e
    have e := (Option.filter_eq_some_iff.1 e).1
    split
    · exact ⟨P.trans ((takeCurrent P.1 e).1.trans (close (takeCurrent P.1 e).1.1 x (takeCurrent P.1 e).2)), m, fun _ x hx => by cases hx⟩
    · exact ⟨P, m, fun h => by cases h⟩

theorem goOn_spec (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) : Goes c b (b.goOn c).2 := by
  unfold Board.goOn
  split
  · exact refl T
  rename_i M _
  dsimp only
  have S := settle_spec (b := { b with told := [], lastKit := none }) (still T)
  generalize Board.settle c _ = u at S ⊢
  replace S := And.intro (via (b := b) _ S.1) S.2
  generalize hr : (if u.1 = true then u else u.2.settle c) = r
  have R : Goes c b r.2 ∧ (r.1 = false → ∀ x ∈ r.2.current, x.sent + 1 = stages c.group.profile → r.2.source x ≠ none) := by
    subst hr
    split
    · exact ⟨S.1, S.2.2⟩
    · exact ⟨S.1.trans (settle_spec S.1.1).1, (settle_spec S.1.1).2.2⟩
  split
  · exact R.1
  · rename_i z
    cases e : r.2.current with
    | none => exact R.1.trans (opens_spec hn R.1.1 e M)
    | some x =>
      exact R.1.trans (via _ (advance_spec (b := { r.2 with current := none }) hn (still R.1.1 ⟨rfl, rfl, rfl, e.symm, rfl, rfl⟩) M
        fun _ => R.2 (by simpa using z) x e))

theorem resume_spec (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) : Goes c b (b.resume c).2 := by
  unfold Board.resume
  split
  · exact (closeFlights T).trans (goOn_spec hn (closeFlights T).1)
  · exact goOn_spec hn T

theorem begin_spec (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) (ctx M : Bytes) : Goes c b (b.begin c ctx M).2 := by
  unfold Board.begin
  dsimp only
  split
  · exact refl T
  · have x := closeFlights T
    exact x.trans (via _ (goOn_spec hn (still x.1)))

theorem add_frame {p S} {x x' : Live} {answers : List Bytes} {t : Bool} (h : x.add p S answers = .ok (x', t)) :
    x'.of = x.of ∧ x'.sent = x.sent ∧ x'.kit = x.kit ∧ x'.nonce = x.nonce := by
  unfold Live.add at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem Loaded.swap {l l' : List Live} {x x' : Live} (h : Loaded c l) (m : x ∈ l) (e : x'.sent = x.sent ∧ x'.kit = x.kit ∧ x'.nonce = x.nonce)
    (sub : ∀ y ∈ l', y = x' ∨ y ∈ l) : Loaded c l' := fun k y my => by
  rcases sub y my with rfl | u
  · rw [e.1, e.2.1, e.2.2]; exact h k x m
  · exact h k y u

/-- The attempt in flight with a new reply. -/
theorem reply_spec {x x' : Live} (T : Tracked c b) (e : b.current = some x) (of : x'.of = x.of)
    (h : x'.sent = x.sent ∧ x'.kit = x.kit ∧ x'.nonce = x.nonce) : Goes c b { b with current := some x' } := by
  refine fewer T rfl rfl (by simp [Board.pending, Board.flights, e, of, h.1, List.Subperm.refl])
    ((loaded T).swap (mem_flights.2 (.inl e)) h fun y m => ?_) fun w h => ⟨w, h, rfl⟩
  rcases mem_flights.1 m with m | m
  · exact .inl (Option.some.inj m).symm
  · exact .inr (mem_flights.2 (.inr m))

theorem takeAhead_spec (T : Tracked c b) (answers : List Bytes) :
    Goes c b (b.takeAhead c answers) ∧ ∀ a ∈ (b.takeAhead c answers).pending, a ∈ b.pending := by
  unfold Board.takeAhead
  split
  · exact ⟨refl T, fun _ m => m⟩
  · rename_i x e
    have e := (Option.filter_eq_some_iff.1 e).1
    split
    · rename_i x' h
      obtain ⟨u, v⟩ := add_frame h
      have p : ({ b with ahead := some x' } : Board).pending = b.pending := by simp [Board.pending, Board.flights, e, u, v.1]
      refine ⟨fewer T rfl rfl (by rw [p]) ((loaded T).swap (mem_flights.2 (.inr e)) v fun y m => ?_) fun w h => ⟨w, h, rfl⟩, fun a m => p ▸ m⟩
      rcases mem_flights.1 m with m | m
      · exact .inr (mem_flights.2 (.inl m))
      · exact .inl (Option.some.inj m).symm
    · refine ⟨(takeAheadOut T e).1.trans (via _ (close (b := { b.tried with ahead := none }) (still (takeAheadOut T e).1.1) x (takeAheadOut T e).2)),
        fun a m => ?_⟩
      simp only [Board.pending, Board.flights, Board.close, Board.tried, List.mem_append, List.map_append] at m ⊢
      simp only [Option.toList_none, List.map_nil, List.not_mem_nil, or_false] at m
      tauto

theorem takeAhead_current (answers : List Bytes) (o : Option Live) :
    ({ b.takeAhead c answers with current := o } : Board) = ({ b with current := o } : Board).takeAhead c answers := by
  unfold Board.takeAhead
  dsimp only
  split
  · rfl
  · split <;> rfl

section
variable (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) (x : Live) (h : ∀ a ∈ b.pending, a.1.key ≠ x.of.key)
include T h

theorem refuse_spec (e : seed_engine.Abort) : Goes c b (b.refuse x e).2 := by
  unfold Board.refuse
  have y := via (b := b) _ (cut (b := b.retell) (still T) x h)
  exact y.trans (closeAhead y.1)

include hn
theorem finish_spec (z) : Goes c b (b.finish c x z).2 := by
  unfold Board.finish
  dsimp only
  generalize (b.counts.passed + _) = n
  have y := close (b := { b with counts := { b.counts with passed := n } }) (still T) x h
  split
  · exact via _ (y.trans (unread y.1))
  · exact via _ (y.trans (goOn_spec hn y.1))

theorem release_spec (T' : Tracked c { b with current := some x }) (own : List Bytes) : ∀ s ∈ b.release c x own, Goes c b s.2 := by
  intro s e
  unfold Board.release at e
  dsimp only at e
  split at e
  · obtain ⟨r, -, rfl⟩ := Option.mem_map.1 e
    rcases r with _ | z
    · exact refuse_spec T x h _
    · exact finish_spec hn T x h z
  · cases e
    split
    · exact refuse_spec T x h _
    · cases openReply .. with
      | none => exact refuse_spec T x h _
      | some common =>
        have := reply_spec (x' := { x with common }) T' rfl rfl ⟨rfl, rfl, rfl⟩
        exact via _ (this.trans (goOn_spec hn this.1))
end

theorem round_spec (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) (answers : List Bytes) : ∀ s ∈ b.round c answers, Goes c b s.2 := by
  intro s hs
  unfold Board.round at hs
  split at hs
  · cases hs
    unfold Board.heard
    split_ifs
    exacts [via _ (goOn_spec (b := { b with waits := false }) hn (still T)), closeFlights T, refl T]
  rename_i x e
  obtain ⟨F, keys⟩ := takeCurrent T e
  dsimp only at hs
  generalize (b.counts.nonces + _) = n₁ at hs
  generalize (b.counts.stages + _) = n₂ at hs
  rcases ite_eq_iff.1 (Option.mem_def.1 hs) with ⟨-, hs⟩ | ⟨-, hs⟩
  · cases hs; exact via _ (refuse_spec (b := { b with current := none, waits := false }) (still F.1) x keys _)
  rcases ite_eq_iff.1 hs with ⟨-, hs⟩ | ⟨-, hs⟩
  · refine via _ (release_spec hn ?_ x ?_ ?_ _ s hs)
    exacts [still F.1, keys, still T ⟨rfl, rfl, rfl, e.symm, rfl, rfl⟩]
  cases hs
  generalize hb : ({ b with current := none, waits := false, counts := _ } : Board) = b'
  have T' : Tracked c b' := by subst hb; exact still F.1
  have keys' : ∀ a ∈ b'.pending, a.1.key ≠ x.of.key := by subst hb; exact keys
  have i : b'.items = b.items ∧ b'.pools = b.pools := by subst hb; exact ⟨rfl, rfl⟩
  split
  · rename_i x' passes h
    obtain ⟨u, v⟩ := add_frame h
    split
    · have T'' : Tracked c { b' with current := some x' } := by subst hb; exact still (reply_spec T e u v).1
      rw [takeAhead_current]
      exact via _ ((takeAhead_spec T'' _).1.trans (goOn_spec hn (takeAhead_spec T'' _).1.1)) i.1 i.2
    · have C := fun more => close (takeAhead_spec T' more).1.1 x' fun a m => u ▸ keys' a ((takeAhead_spec T' more).2 a m)
      exact via _ ((takeAhead_spec T' _).1.trans ((C _).trans (goOn_spec hn (C _).1))) i.1 i.2
  · exact via _ (refuse_spec T' x keys' _) i.1 i.2

end Refine.Serac.Proof.Armed
