import Sylvanite.Proof.Impl.Pw.WebParties
import Sylvanite.Proof.Impl.Pw.Limit
/-! Running `Act`, and ready.rs and limit.rs on the ledger of WebCode. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web

variable {η K St SK α β ρ : Type}

section
variable (a : ∀ q : Call K St SK, η → q.Ans × η)

def ev (p : Act K St SK α) (d : Desk) (h : η) : Option ((Except Why α × Desk) × η) := exec a (p.run d) h

@[simp] theorem ev_bind (p : Act K St SK α) (k : α → Act K St SK β) (d h) : ev a (p >>= k) d h =
    (ev a p d h).bind fun o => match o.1.1 with | .ok x => ev a (k x) o.1.2 o.2 | .error e => some ((.error e, o.1.2), o.2) := by
  refine (exec_bind a (p.run d) _ h).trans ?_
  unfold ev
  rcases exec a (p.run d) h with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem ev_catch (p : Act K St SK α) (k : Why → Act K St SK α) (d h) : ev a (tryCatch p k) d h =
    (ev a p d h).bind fun o => match o.1.1 with | .ok x => some ((.ok x, o.1.2), o.2) | .error e => ev a (k e) o.1.2 o.2 := by
  refine (exec_bind a (p.run d) _ h).trans ?_
  unfold ev
  rcases exec a (p.run d) h with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem ev_pure (x : α) (d h) : ev a (pure x) d h = some ((.ok x, d), h) := rfl
@[simp] theorem ev_throw (e) (d h) : ev a (throw e : Act K St SK α) d h = some ((.error e, d), h) := rfl
@[simp] theorem ev_fail (e) (d h) : ev a (Web.fail e : Act K St SK α) d h = some ((.error (some e), d), h) := rfl
@[simp] theorem ev_mk (x : Except Why α) (d h) : ev a (ExceptT.mk (pure x)) d h = some ((x, d), h) := rfl
@[simp] theorem ev_map (f : α → β) (p : Act K St SK α) (d h) :
    ev a (f <$> p) d h = (ev a p d h).map fun o => ((o.1.1.map f, o.1.2), o.2) := by
  rw [← bind_pure_comp, ev_bind]
  rcases ev a p d h with _ | ⟨⟨_ | _, _⟩, _⟩ <;> rfl
@[simp] theorem ev_lift (p : Act K St SK α) (d h) :
    ev a (ExceptT.lift p.run) d h = (ev a p d h).map fun o => ((.ok o.1.1, o.1.2), o.2) := by
  refine (exec_bind a (p.run d) _ h).trans ?_
  unfold ev
  rcases exec a (p.run d) h with _ | _ <;> rfl
@[simp] theorem ev_get (d h) : ev a get d h = some ((.ok d, d), h) := rfl
theorem ev_party (p : Party K St SK α) (d h) :
    ev a (party p) d h = (cut a p (h, d.faults)).map fun o => ((o.1, { d with faults := o.2.2 }), o.2.1) := by
  refine (exec_map a ..).trans ?_
  unfold cut
  rcases exec a (faulty p.run d.faults) h with _ | _ <;> rfl
@[simp] theorem ev_read (d h) : ev a Web.read d h =
    some ((d.ledger.head?.join.elim (.error none) .ok, { d with ledger := d.ledger.tail }), h) := rfl
@[simp] theorem ev_write (x d h) : ev a (Web.write x) d h = some ((d.ledger.head?.join.elim (.error none) fun _ => .ok (),
    { d with ledger := d.ledger.tail, written := d.written ++ [x] }), h) := rfl
@[simp] theorem ev_charged (x d h) : ev a (charged x) d h = some ((.ok (charge (d.rate, d.rate) (x, x) 1 d.now), d), h) := rfl

/-- The unit goes back. -/
def back (d : Desk) : Desk := match d.ledger with
  | some x :: t => { d with ledger := t.tail, written := d.written ++ [x - d.rate.every] }
  | t => { d with ledger := t.tail }

theorem ev_guarded (p : Party K St SK α) (d h) {x y t new z} (e : d.ledger = some x :: some y :: t)
    (u : charge (d.rate, d.rate) (x, x) 1 d.now = .ok (new, z)) : ev a (guarded p) d h =
    (cut a p (h, d.faults)).map fun o =>
      let d' := { d with ledger := t, written := d.written ++ [new], faults := o.2.2 }
      ((o.1, if o.1 matches .error (some .badServer) then d' else back d'), o.2.1) := by
  simp only [guarded, ev_bind, ev_read, e, List.head?_cons, Option.join_some, Option.elim_some, Option.bind_some, ev_charged,
    u, ev_write, List.tail_cons, ev_lift, ev_party]
  rcases cut a p (h, d.faults) with _ | ⟨o, h', f⟩
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rcases o with (_ | x) | _
  case error.some => cases x <;> rcases t with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  all_goals rcases t with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
end

/-- The desk that the machine values stand for. -/
def desk (f : List Bool) (l : Lim) (r : Shelf) : Desk where
  rate := rateV l.rate
  now := l.now.val
  ledger := l.ledger.1.map (·.map (·.val))
  get := r.get
  swap := r.swap
  faults := f
  records a := (r.records a).map bV
  written := l.ledger.2.map (·.val)
  stored := r.stored

theorem charge_cases (l : Lim) (x : U64) : ∃ c, quota.charge (Array.make 2#usize [l.rate, l.rate])
    (Array.make 2#usize [x, x]) 1#u64 l.now = .ok c ∧
    ((∃ a y, c = .Ok a ∧ Array.index_usize a 0#usize = .ok y ∧ ∃ z,
      charge (rateV l.rate, rateV l.rate) (x.val, x.val) 1 l.now.val = .ok (y.val, z)) ∨
    ∃ e y, c = .Err e ∧ errV e = some y ∧ charge (rateV l.rate, rateV l.rate) (x.val, x.val) 1 l.now.val = .error y) := by
  obtain ⟨c, e, g⟩ := WP.spec_imp_exists
    (charge_spec (Array.make 2#usize [l.rate, l.rate]) (Array.make 2#usize [x, x]) 1#u64 l.now)
  have g : resV (fun a : Array U64 2#usize => (a.val[0]!.val, a.val[1]!.val)) c =
      some (charge (rateV l.rate, rateV l.rate) (x.val, x.val) 1 l.now.val) := g
  refine ⟨c, e, ?_⟩
  rcases c with a | er
  · obtain ⟨w, e, h⟩ := WP.spec_imp_exists (Array.index_usize_spec a 0#usize (by simp))
    exact .inl ⟨a, w, rfl, e, a.val[1]!.val, by rw [← Option.some.inj g, h]; simp⟩
  · obtain ⟨y, g6, g7⟩ := resV_err_eq g; exact .inr ⟨er, y, rfl, g6, g7⟩

variable (a : ∀ q : Call K St SK, η → q.Ans × η)

theorem ready_does (l : Lim) (f r h) : ready.ready ledger l 0#usize ⦃ x l' =>
    ev a Web.ready (desk f l r) h = some ((failV id x, desk f l' r), h) ⦄ := by
  obtain ⟨⟨s, w⟩, rate, now⟩ := l
  unfold ready.ready Web.ready
  rcases s with _ | ⟨_ | x, s⟩
  · simp [ledger, okOr, desk, failV, errV]
  · simp [ledger, okOr, desk, failV, errV]
  obtain ⟨c, e, ⟨_, _, rfl, -, _, u⟩ | ⟨_, y, rfl, z, u⟩⟩ := charge_cases ⟨(x :: s, w), rate, now⟩ x <;>
    rcases s with _ | ⟨_ | _, s⟩ <;> simp [ledger, okOr, doneOr, desk, failV, errV, e, u] <;> exact z.symm

theorem settle_back (l : Lim) : ∃ l', limit.settle ledger l 0#usize false = .ok l' ∧ ∀ f r, desk f l' r = back (desk f l r) := by
  obtain ⟨⟨g, w⟩, rate, now⟩ := l
  have sub (x : U64) : (core.num.U64.saturating_sub x rate.every_ms).val = x.val - rate.every_ms.val := by
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    have := x.bv.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases g with _ | ⟨_ | _, _ | ⟨_ | _, g⟩⟩ <;>
    simp [ledger, okOr, doneOr, desk, limit.settle, limit.give_back, back, sub, rateV, Std.lift]

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {I : host.Host η K St SK} (H : HostSpec I)

/-- The form of the guarded functions of limit.rs, after `taken`. -/
theorem guarded_does {σ} {x : Result (Res ρ × η × List Bool)} {s p} {v : ρ → α} {ok} (hx : Cuts H x s p v ok) (l : Lim) (r)
    (j : σ) : (do
      let (t, l1) ← limit.reserve ledger l 0#usize
      match t with
      | .Ok _ =>
        let (r1, h1) ← x
        let b ← limit.bad r1
        let l2 ← limit.settle ledger l1 0#usize b
        .ok (limit.Step.Done r1, h1, l2)
      | .Err e => .ok (.Refused e j, s, l1)) ⦃ t s' l' => ∃ y, porter.taken t = .ok y ∧
      ev H.ans (guarded p) (desk s.2 l r) s.1 = some ((failV v y, desk s'.2 l' r), s'.1) ∧ ∀ a, y = .Ok a → ok a ⦄ := by
  obtain ⟨⟨g, w⟩, rate, now⟩ := l
  obtain ⟨⟨r1, h1⟩, e1, g1, g2⟩ := WP.spec_imp_exists hx
  rcases g with _ | ⟨_ | y, g⟩
  · simp [limit.reserve, guarded, ledger, okOr, desk, failV, errV, porter.taken]
  · simp [limit.reserve, guarded, ledger, okOr, desk, failV, errV, porter.taken]
  obtain ⟨c, e, ⟨A, n, rfl, i, _, u⟩ | ⟨_, y, rfl, z, u⟩⟩ := charge_cases ⟨(y :: g, w), rate, now⟩ y
  swap
  · rcases g with _ | ⟨_ | _, s⟩ <;> simp [limit.reserve, guarded, ledger, okOr, doneOr, desk, failV, errV, e, u, porter.taken] <;> exact z.symm
  rcases g with _ | ⟨_ | y', g⟩
  · simp [limit.reserve, guarded, ledger, okOr, doneOr, desk, failV, errV, e, u, i, porter.taken]
  · simp [limit.reserve, guarded, ledger, okOr, doneOr, desk, failV, errV, e, u, i, porter.taken]
  have E := ev_guarded H.ans p (desk s.2 ⟨(some y :: some y' :: g, w), rate, now⟩ r) s.1 rfl u
  erw [g1] at E
  replace E : _ = some ((failV v r1, if failV v r1 matches .error (some .badServer) then desk h1.2 ⟨(g, w ++ [n]), rate, now⟩ r
      else back (desk h1.2 ⟨(g, w ++ [n]), rate, now⟩ r)), h1.1) := E.trans (by simp only [desk, List.map_append]; rfl)
  obtain ⟨l2, e2, k⟩ := settle_back ⟨(g, w ++ [n]), rate, now⟩
  have R : limit.reserve ledger ⟨(some y :: some y' :: g, w), rate, now⟩ 0#usize = .ok (.Ok (), ⟨(g, w ++ [n]), rate, now⟩) := by
    simp [limit.reserve, ledger, okOr, doneOr, e, i]
  rw [R, E, ← k]
  simp only [bind_tc_ok, uncurry_apply_pair, e1]
  rcases r1 with o | x
  · simp only [limit.bad, bind_tc_ok, e2, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨_, rfl, rfl, g2⟩
  · cases x <;> simp only [limit.bad, bind_tc_ok, e2, WP.spec_ok, WP.uncurry'_pair]
    case BadServer => simp [limit.settle, porter.taken, failV, errV]
    all_goals exact ⟨_, rfl, rfl, nofun⟩

include H in
theorem flaky_calm : Calm (flaky I) where
  rand h g := by
    obtain ⟨⟨_, _⟩, e, _, rfl, -⟩ := WP.spec_imp_exists (H.rand h.1 32#usize (by simp))
    simp only [flaky, e, bind_tc_ok, uncurry_apply_pair]
    split <;> exact fun e => by cases Result.ok_injective e
  hard h c s y g := by
    obtain ⟨⟨_, _⟩, e, _, rfl, -⟩ := WP.spec_imp_exists (H.hard h.1 c s y)
    simp only [flaky, e, bind_tc_ok, uncurry_apply_pair]
    split <;> exact fun e => by cases Result.ok_injective e

theorem enrolled_does (s l r p) (secret resp : Str) (hp : WaitingWf p) (hs : Small secret.val) :
    limit.enrolled (flaky I) ledger s l p secret resp ⦃ t s' l' => ∃ y, porter.taken t = .ok y ∧
      ev H.ans (guarded (Harden.enrolled (waitingV p) (sV secret) (sV resp))) (desk s.2 l r) s.1 =
        some ((failV bV y, desk s'.2 l' r), s'.1) ∧ ∀ a, y = .Ok a → a.length ≤ num(333 + digestBytes) + secret.length ⦄ := by
  rw [enrolled_late (flaky_calm H) fun l => (settle_back l).imp fun _ => And.left]
  exact guarded_does H (enrolled_cuts H s p secret resp hp hs) l r p

end Sylvanite.Impl.Pw.WebPlay
