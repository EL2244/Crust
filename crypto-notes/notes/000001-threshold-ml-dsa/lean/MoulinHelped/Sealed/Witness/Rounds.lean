import MoulinHelped.Sealed.Witness.Steps
/-! # Rounds of the network at a fixed table -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase Coins hear send asked answered proceed share)
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {i : Party G}
  {dec : Bytes → Inner G} {th rid : Dig} {d : ℕ} {w : Party G → Word G} {b : Party G → Message G} {y : Party G → Party G → Mac} {t : Task G}
  {c : Config (layered D)} {ar : List (Request (types G V))} {a : Party G → Proc G}

/-- What a round of the batch keeps. -/
def Kept (a a' : Proc G) (m : Memory G) : Prop := a'.memory = m ∧ a'.source = a.source ∧ a'.first = a.first ∧ a'.phase = a.phase ∧ a'.quick = a.quick
theorem Stand.next {a : Proc G} (h : Stand t rid th d a) (th' r n) {m : Memory G} (hb : m.batch.isSome) :
    Stand t rid th' (d + 1) { a with th := th', past := r :: a.past, memory := m, age := n } := by
  have := h.depth; have := h.pos
  refine ⟨h.task, h.rid, rfl, h.live, ?_, Nat.succ_ne_zero _⟩
  unfold Proc.depth at *; split_ifs at * <;> simp_all
/-- The memory after the deposit. -/
def deposited (δ : Vals) (i : Party G) (m : Memory G) : Memory G := (pool m).elim m fun x =>
  { m with phases := update m.phases 0 (some { x.1 with own := update x.1.own .part (depositShare x.1.transcript.task i x.2 (update x.1.own .pad δ)) }) }
theorem relay_ran (hK : Keyed K st) (hp : t.parties = univ) (hs : t.holders = univ) (hW : D.wire.Undoes dec) (h : At c st ar t a)
    (sa : ∀ j, Stand t rid th d (a j) ∧ (a j).waits) (ca : Carried o K dec th d w b y) (sp : Bool) {r : Broadcast G} (hr : r.request.1 = [])
    {z : Party G → Response G} {y' : Dig → Party G → Party G → Mac} {m m' : Dig → Party G → Memory G}
    (inner : ∀ th' i, eval (needsAt o i (st i) rid th th') (Sessions.step (V := V) D.level i (st i).1 (eval (wants o i (st i)) ((a i).coins i r.sid)) (a i).memory 0
      (.inr (.reply (common t sp b r) (handedTo t sp b i) fun j => y j i))) = ((z i, y' th' i), m th' i)) (hb : ∀ th' i, (m th' i).batch.isSome)
    {b' : Party G → Message G} (nar : ∀ i, Narrow (b' i)) (out : (∀ i, z i = .sent (b' i)) ∧ m' = m ∨ y' = 0 ∧ ∃ δ : Party G → Vals, ∀ i, z i = .quiet ∧ ∀ th', m' th' i = deposited (δ i) i (m th' i) ∧
      ∃ x ∈ pool (m th' i), δ i = padAt o K (o (.inr (.hash (.deposit rid x.2.maskedKey)))) univ i ∧
        b' i = if i ∈ t.signers then {} else { sum := depositShare x.1.transcript.task i x.2 (update x.1.own .pad (δ i)) }) :
    ∃ th' w' c' a', ran o (relay D dec t sp r (th, w)) c = ((th', w'), c') ∧ c'.log.pub = c.log.pub ∧ At c' st ar t a' ∧
      (∀ j, Stand t rid th' (d + 1) (a' j) ∧ Kept (a j) (a' j) (m' th' j)) ∧ Carried o K dec th' (d + 1) w' b' (y' th') := by
  obtain ⟨sd, sd', op⟩ := ca.opened (D := D) c
  let sum (i : Party G) : Option Mark := if w i matches .sealed _ then some (sumFor w i) else none
  have hsum (i) : sum i = if d = 1 then none else some (dueAt o K .view th univ i) := by
    by_cases hd : d = 1
    · obtain ⟨⟨u, v, e⟩, -⟩ := (if_pos hd).mp (ca i); simp only [sum, e, hd, if_true]; rfl
    · obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp (ca i)
      rw [if_neg hd, ← ca.sum hd]; simp only [sum]; rw [if_pos (by rw [e])]
  let list (i : Party G) : Dig := o (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sum i))))
  let th' : Dig := o (.inr (.hash (.view th (common t sp b r) list)))
  let a' (i : Party G) : Proc G := { a i with th := th', past := common t sp b r :: (a i).past, memory := m' th' i }
  have step (i) := eval_reply (D := D) hK hp hs (sa i).1 (list := list) (r := common t sp b r) rfl (hsum i) hr (th' := th') rfl (z := ((z i, y' th' i), m th' i))
    ((eval_inner ..).trans (by rw [(sa i).1.rid]; exact inner th' i)) (hb th' i)
  have hb' (i) : (m' th' i).batch.isSome := by
    rcases out with ⟨-, rfl⟩ | ⟨-, δ, u⟩
    · exact hb th' i
    · obtain ⟨e, x, hx, -⟩ := (u i).2 th'
      rw [e, deposited, show pool (m th' i) = some x from hx]; exact hb th' i
  have said : ∃ w', (∀ i, eval (wants o i (st i)) ((a i).reply i D (st i).1 (common t sp b r) (handedTo t sp b i) (fun j => y j i) (sum i) list) = some (w' i, a' i)) ∧
      Carried o K dec th' (d + 1) w' b' (y' th') := by
    rcases out with ⟨u, rfl⟩ | ⟨rfl, δ, u⟩
    · choose hs' sd'' e using fun i => (step i).1 _ (u i)
      exact ⟨_, e, fun j => (if_neg (by have := (sa j).1.pos; omega)).mpr ⟨_, _, _, rfl,
        hW _ _ _ ({ b' j with seeds := fun _ => none }, _, _) (nar j) rfl⟩⟩
    · choose em x hx eδ eb using fun i => (u i).2 th'
      choose hs' e using fun i => (step i).2 (u i).1 (x i).1 (x i).2 (hx i)
      simp only [← eδ, ← eb] at e
      refine ⟨_, fun i => (e i).trans (congrArg (fun v => some (_, v)) ?_), fun j => (if_neg (by have := (sa j).1.pos; omega)).mpr ⟨_, _, _, rfl,
        hW _ _ _ ({ b' j with seeds := fun _ => none }, _, _) (nar j) rfl⟩⟩
      simp only [a', em, deposited, show pool (m th' i) = some (x i) from hx i, Option.elim_some]
  obtain ⟨w', e, car⟩ := said
  obtain ⟨c', r', p, at'⟩ := h.toAll o (fun i => .reply (common t sp b r) (handedTo t sp b i) (fun j => y j i) (sum i) list) w' a'
    (fun i => by unfold Proc.take; rw [if_neg (by simp [(sa i).1.live])]; dsimp only; rw [if_pos (sa i).2]; exact e i)
    fun i => ⟨(sa i).1.task, ((sa i).1.next th' _ (a i).age (hb' i)).depth.trans_ne (Nat.succ_ne_zero _)⟩
  refine ⟨th', w', c', _, ?_, p, at', fun j => ⟨(sa j).1.next th' _ _ (hb' j), rfl, rfl, rfl, rfl, rfl⟩, car⟩
  unfold relay
  rw [ran_then o (ran_each o op), ran_then o (ran_each o (v := list) fun i => ran_point ..), ran_then o (ran_point ..)]
  exact (ran_then o r').trans rfl

/-! ## Rounds 1 and 2 -/
def fresh (o : Tables G) (st : Party G → Store G) (t : Task G) (i : Party G) : Proc G := { t := t, source := (0, 0), nonce := wants o i (st i) (.nonce (0, 0)) }
theorem greet_ran {pub} (adm : ∀ i, Admits i (st i).1 t) : let u i := (fresh o st t i).nonce; let h : Dig := o (.inr (.hash (.part 0 0 none)))
    ∃ c', ran o (greet D t) ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩ = ((o (.inr (.hash (.view (o (.inr (.hash (.rid t u)))) {} fun _ => h))), u, h), c') ∧
      c'.log.pub = pub ∧ At c' st [] t (fresh o st t) ∧ (∀ i, (c'.state i).2.procs 1 = none) ∧ ∀ j rid, ages c'.log j rid = [] := by
  intro u h
  let c : Config (layered D) := ⟨⟨pub, []⟩, fun i => (st i, {}), ()⟩
  have s (i) : stepAt o c i (.inr (.start 0 t (0, 0))) = ((.nonce (u i), none), { procs := update (fun _ => none) 0 (some (fresh o st t i)) }) := by
    simp only [stepAt, Desk.step, c, adm i, and_self, if_true, eval_map, ev_nonce]; rfl
  obtain ⟨c', r, p, ev, st', -⟩ := ran_tells o id injective_id 0 (fun _ => .inr (.start 0 t (0, 0))) (fun | .nonce u => u | _ => (0 : Dig)) c nofun nofun
  simp only [id, s] at r ev st'
  have mem {z} (m : z ∈ c'.log.events) : ∃ j, z = .step j 0 (.inr (.start 0 t (0, 0))) (.nonce (u j), none) [] := by
    rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn] at m
    exact m.elim (fun ⟨j, e⟩ => ⟨j, e.symm⟩) nofun
  have ag (j rid) : ages c'.log j rid = [] := by rw [ages_round c.log c'.log 0 _ _ ev]; rfl
  refine ⟨c', (ran_then o r).trans rfl, p, ⟨fun i m => (mem m).elim nofun, fun i => by rw [st']; exact ⟨rfl, rfl, by simp⟩,
    fun _ _ _ _ ⟨_, _, m⟩ => (mem m).elim nofun, fun _ _ _ _ _ _ _ _ m => (mem m).elim nofun, fun j _ rid => by simp [ag],
    fun _ _ _ _ _ m => (mem m).elim fun _ e => by cases e; exact ⟨rfl, nofun⟩, fun i q hq => by rw [st']; simp [show q ≠ 0 by omega]⟩, fun i => by rw [st']; simp, ag⟩
/-- The run of party i after its deal. -/
def dealt (t : Task G) (T : Table G) (i : Party G) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) : Batch G :=
  ⟨i, ⟨t, [{}]⟩, ⟨fun j => (T i j, T j i), 0, 0⟩, [(s, s.body ⟨fun j => (T i j, T j i), 0, 0⟩)], some k, none⟩
attribute [local irreducible] Plan.party Task.plan
theorem eval_start (n : (x : Need G) → x.Ans) {l} (adm : Admits i l t) {T : Table G} (hT : ∀ j, n (.stream t j true) = T i j ∧ n (.stream t j false) = T j i)
    {s k K₀} (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : (eval n (Sessions.begin t i l {})).1.1 = .sent (s.body (dealt t T i s k).own) ∧
      (eval n (Sessions.begin t i l {})).2 = { batch := some (dealt t T i s k) } := by
  unfold Sessions.begin
  rw [if_pos ⟨rfl, adm⟩, eval_bind, e]
  dsimp only
  generalize hk : eval n (each G.n _) = ks
  obtain rfl : ks = fun j => (T i j, T j i) := by
    rw [← hk, eval_each]; funext j; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, (hT j).1, (hT j).2]
  rw [e', eval_bind, eval_send, eval_pure]
  exact ⟨rfl, rfl⟩
theorem eval_begin (hp : t.parties = univ) (adm : Admits i (st i).1 t) {T : Table G} (hT : ∀ k a b, o (.inr (.streams k a b)) = T a b) {s k K₀}
    (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : let u i := (fresh o st t i).nonce; let h : Dig := o (.inr (.hash (.part 0 0 none)))
    let rid : Dig := o (.inr (.hash (.rid t u))); let th : Dig := o (.inr (.hash (.view rid {} fun _ => h)))
    ∃ x x', eval (wants o i (st i)) ((fresh o st t i).begin i D (st i).1 u fun _ => h) = some (.deal (s.body (dealt t T i s k).own) x x',
      { fresh o st t i with rid := rid, first := th, th := th, memory := { batch := some (dealt t T i s k) } }) := by
  intro u h rid th
  obtain ⟨e₁, e₂⟩ := eval_start (needsAt o i (st i) rid th th) adm (T := T) (fun j => by
    constructor <;> rw [needsAt, needs, eval_bind] <;> exact hT (wants o i (st i) (.runKey j rid)) _ _) e e'
  have r₁ : o (.inr (.hash (.rid (fresh o st t i).t (only (fresh o st t i).t.parties u)))) = rid := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  have r₂ : o (.inr (.hash (.view rid {} (only (fresh o st t i).t.parties fun _ => h)))) = th := by
    rw [show (fresh o st t i).t = t from rfl, hp, only_univ]
  unfold Proc.begin
  rw [eval_bind, if_neg fun v => v.elim (· rfl) (· rfl)]
  simp only [eval_bind, ev_hash, wants_hash, eval_pure]
  rw [r₁, r₂, eval_inner]
  generalize hz : Hop.eval (needsAt _ _ _ _ _ _) (Sessions.step _ _ _ _ _ _ _) = z
  have hz' : eval (needsAt o i (st i) rid th th) (Sessions.begin t i (st i).1 {}) = z := hz
  rw [hz'] at e₁ e₂
  rw [e₁, e₂]
  exact ⟨_, _, rfl⟩
end MoulinHelped.Sealed.Seen
