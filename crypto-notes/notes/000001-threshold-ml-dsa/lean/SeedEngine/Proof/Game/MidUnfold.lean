import SeedEngine.Proof.Game.MidSteps
/-! Equations for single calls on the helper and on the tape. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {V : Vault G} {Tp : Tape G} {β : Type} {mode : Bool}

/-- The helper's state with another state of the functionality. -/
abbrev Vault.setF (V : Vault G) (F : G.Func) : Vault G := { V with F := F }

@[simp] theorem lift_pure (a : β) : lift (G := G) (pure a) = pure a := rfl
theorem lift_bind {α : Type} (p : Prog G.Hash (Hash.Ans G) α) (f : α → Prog G.Hash (Hash.Ans G) β) :
    lift (p >>= f) = lift p >>= fun a => lift (f a) := via_bind _ _ _
theorem lift_map {α : Type} (p : Prog G.Hash (Hash.Ans G) α) (f : α → β) : lift (f <$> p) = f <$> lift p := via_map _ _ _
theorem lift_call (z : G.Hash) : lift (call z) = call (Low.hash z) := via_call _ _
theorem lift_sample (p : PMF β) : lift (G := G) (sample p) = sample p := rfl

theorem plain_pure (a : β) : plain (G := G) (pure a) = pure a := rfl
theorem plain_bind {α : Type} (p : G.Acts α) (f : α → G.Acts β) : plain (p >>= f) = plain p >>= fun a => plain (f a) :=
  via_bind _ _ _
theorem plain_map {α : Type} (p : G.Acts α) (f : α → β) : plain (f <$> p) = f <$> plain p := via_map _ _ _
theorem plain_call (c : G.Adv) : plain (call c) = adv c := via_call _ _
theorem plain_sample (p : PMF β) : plain (G := G) (sample p) = sample p := rfl
theorem acts_via (p : G.Acts β) : ((acts p).via fun d => (call (Sum.inl d) : Plays G _)) = plain p := by
  unfold acts plain
  rw [via_via]
  exact congrArg p.via (funext fun c => via_call _ _)

/-! ## One call on the helper -/

theorem inner_eq (c : Ext G) : inner X M mode c (V, Tp) = (lawWith (tape X) (vault₀ X M mode c V) Tp).map
    fun r => (r.1.1, { r.1.2 with foul := V.foul ∨ ¬ Fair M V c }, r.2) := by
  rw [inner, under, vault, lawWith_map, PMF.map_comp]; rfl

theorem law_adv (c : G.Adv) (s : Vault G × Tape G) : lawWith (inner X M mode) (adv c) s = inner X M mode (.inl (.inr c)) s :=
  lawWith_call _ _ _
theorem law_usr (c : G.User) (s : Vault G × Tape G) : lawWith (inner X M mode) (usr c) s = inner X M mode (.inl (.inl c)) s :=
  lawWith_call _ _ _
theorem law_help (c : Help G) (s : Vault G × Tape G) : lawWith (inner X M mode) (help c) s = inner X M mode (.inr c) s :=
  lawWith_call _ _ _

theorem or_fair {a b : Prop} (h : b) : (a ∨ ¬ b) = a := propext ⟨fun k => k.resolve_right (not_not.2 h), .inl⟩

/-- A call of the adversary, fair or not. -/
theorem run_adv' (c : G.Adv) : lawWith (inner X M mode) (adv c) (V, Tp) =
    (lawWith (tape X) (lift (adversary M c V.F)) Tp).map
      fun r => (r.1.1, { V with F := r.1.2, foul := V.foul ∨ ¬ Fair M V (.inl (.inr c)) }, r.2) := by
  rw [law_adv, inner_eq, vault₀, lawWith_map, PMF.map_comp]; rfl

/-- A fair call of the adversary. -/
theorem run_adv {c : G.Adv} (hf : Fair M V (.inl (.inr c))) : lawWith (inner X M mode) (adv c) (V, Tp) =
    (lawWith (tape X) (lift (adversary M c V.F)) Tp).map fun r => (r.1.1, V.setF r.1.2, r.2) := by
  rw [run_adv', or_fair hf]

/-- A fair call that the functionality answers at once. -/
theorem run_adv_pure {c : G.Adv} (hf : Fair M V (.inl (.inr c))) {a : Adv.Ans G c} {F : G.Func}
    (e : adversary M c V.F = pure (a, F)) : lawWith (inner X M mode) (adv c) (V, Tp) = .pure (a, V.setF F, Tp) := by
  rw [run_adv hf, e, lift_pure, lawWith_pure, PMF.pure_map]

theorem seq_adv_pure {c : G.Adv} (hf : Fair M V (.inl (.inr c))) {a : Adv.Ans G c} {F : G.Func}
    (e : adversary M c V.F = pure (a, F)) (k : Adv.Ans G c → Plays G β) :
    lawWith (inner X M mode) (adv c >>= k) (V, Tp) = lawWith (inner X M mode) (k a) (V.setF F, Tp) := by
  rw [lawWith_seq, run_adv_pure hf e, PMF.pure_bind]

/-- The value of a program that returns at once. -/
def atOnce {Q α : Type} {R : Q → Type} (d : α) : Prog Q R α → α
  | .ret a => a
  | _ => d

/-- The state after `go`, `name` and `judge`, the values of `show`, and the answer and state of `spoil`. -/
def goF (M : G.Program → G.Matching) (F : G.Func) (i : G.H) (n : ℕ) : G.Func := (atOnce ((), F) (adversary M (.go i n) F)).2
def nameF (M : G.Program → G.Matching) (F : G.Func) (rid : G.Dg) (e : G.Replies) : G.Func :=
  (atOnce ((), F) (adversary M (.name rid e) F)).2
def judgeF (M : G.Program → G.Matching) (F : G.Func) (i : G.H) (n : ℕ)
    (o : Option (G.Dg × G.Replies × ((p : G.Place) → Option (G.kind (G.sort p)).V) × G.Outs)) : G.Func :=
  (atOnce ((), F) (adversary M (.judge i n o) F)).2
def showF (M : G.Program → G.Matching) (F : G.Func) (rid : G.Dg) (S : Finset G.Place) : G.Replies :=
  (atOnce (0, F) (adversary M (.show rid S) F)).1
def spoilF (M : G.Program → G.Matching) (F : G.Func) (rid : G.Dg) :
    Option (G.Rest × G.Cars × (G.H → Option G.Priv)) × G.Func := atOnce (none, F) (adversary M (.spoil rid) F)
/-- The points of `C` on lasting wires. -/
def pointsF (F : G.Func) : G.H → G.Lass := fun j => if j ∈ G.corrupt then F.store.at (some j) else 0

section Calls
variable {F : G.Func} {i : G.H} {n : ℕ} {rid : G.Dg} {B : G.Record}

theorem goF_eq (hs : F.stand i n = .joined rid) (hB : F.records rid = some B) (hj : B.Joined) :
    goF M F i n = { F with stand := put F.stand i n (.going rid 1), went := put F.went i n (some (B.req.prog, rid)) } := by
  simp only [goF, adversary, atOnce, Prog.pure_eq, hs, hB, if_pos hj]

theorem nameF_eq (hB : F.records rid = some B) (hj : B.Joined) (lt : B.stage < B.req.prog.span) (e : G.Replies) :
    nameF M F rid e = F.note rid { B with
      named := fun p => if B.req.prog.round p = B.stage + 1 ∧ B.req.prog.target p = none then e p else B.named p
      stage := B.stage + 1 } := by
  simp only [nameF, adversary, atOnce, Prog.pure_eq, hB, if_pos (And.intro hj lt)]

theorem showF_eq (hB : F.records rid = some B) (hj : B.Joined) (h : ∃ j x, B.priv j = some x) {S : Finset G.Place} {p : G.Place}
    (hp : p ∈ S) (hr : B.req.prog.round p ≤ B.stage + 1) (ho : B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) :
    showF M F rid S p = B.req.prog.truth (B.hand (F.streams B.req.prog rid)) (privs B h)
      (B.run (F.streams B.req.prog rid) h.choose_spec.choose) p := by
  simp only [showF, adversary, atOnce, Prog.pure_eq, hB]
  rw [dif_pos ⟨hj, hp, hr, ho, h⟩]; rfl

theorem showF_not {S : Finset G.Place} {p : G.Place} (hp : p ∉ S) : showF M F rid S p = 0 := by
  simp only [showF, adversary, atOnce, Prog.pure_eq]
  split
  · rw [dif_neg fun k => hp k.2.1]
  · rfl

theorem spoilF_eq (hB : F.records rid = some B) (hS : ¬ B.req.prog.Sealed) (hj : B.Joined) (hf : B.first = none) :
    spoilF M F rid = (some ((M B.req.prog).rest (F.streams B.req.prog rid), B.car, B.priv), F.note rid { B with spoiled := True }) := by
  simp only [spoilF, adversary, atOnce, Prog.pure_eq, hB, if_pos (And.intro hS (And.intro hj hf))]

theorem judgeF_fail (hs : (∃ rid r, F.stand i n = .going rid r) ∨ ∃ rid, F.stand i n = .joined rid) :
    judgeF M F i n none = { F with stand := put F.stand i n .over } := by
  rcases hs with ⟨rid, r, hs⟩ | ⟨rid, hs⟩ <;> simp only [judgeF, adversary, atOnce, Prog.pure_eq, hs]

theorem judgeF_pass {r : ℕ} {x : G.Priv} (hs : F.stand i n = .going rid r) (hB : F.records rid = some B) (hx : B.priv i = some x)
    {g e got y} (ha : B.Allows (F.streams B.req.prog rid) x e) (hg : B.first.elim (F.made g = none) fun a => a.1 = g) :
    judgeF M F i n (some (g, e, got, y)) =
      { F.note rid { B with first := some (g, (B.first.map (·.2)).getD y) } with
        stand := put F.stand i n (.passed (B.result (F.streams B.req.prog rid) x rid i g got ((B.first.map (·.2)).getD y)))
        made := update F.made g (some (B.outputs (F.streams B.req.prog rid) x rid))
        holds := fun j g' => F.holds j g' ∨ (j = i ∧ g' = g) } := by
  simp only [judgeF, adversary, atOnce, Prog.pure_eq, hs, hB, hx, if_pos (And.intro ha hg)]
end Calls

theorem seq_points (k : (G.H → G.Lass) → Plays G β) :
    lawWith (inner X M mode) (adv .points >>= k) (V, Tp) = lawWith (inner X M mode) (k (pointsF V.F)) (V, Tp) :=
  seq_adv_pure (c := .points) trivial rfl k

theorem seq_go (i : G.H) (n : ℕ) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (adv (.go i n) >>= k) (V, Tp) = lawWith (inner X M mode) (k ()) (V.setF (goF M V.F i n), Tp) :=
  seq_adv_pure (c := .go i n) trivial rfl k

theorem seq_name (rid : G.Dg) (e : G.Replies) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (adv (.name rid e) >>= k) (V, Tp) =
      lawWith (inner X M mode) (k ()) (V.setF (nameF M V.F rid e), Tp) :=
  seq_adv_pure (c := .name rid e) trivial rfl k

theorem seq_show {rid : G.Dg} {S : Finset G.Place} (hf : Fair M V (.inl (.inr (.show rid S)))) (k : G.Replies → Plays G β) :
    lawWith (inner X M mode) (adv (.show rid S) >>= k) (V, Tp) = lawWith (inner X M mode) (k (showF M V.F rid S)) (V, Tp) :=
  seq_adv_pure (c := .show rid S) hf rfl k

theorem seq_spoil (rid : G.Dg) (k : Option (G.Rest × G.Cars × (G.H → Option G.Priv)) → Plays G β) :
    lawWith (inner X M mode) (adv (.spoil rid) >>= k) (V, Tp) =
      lawWith (inner X M mode) (k (spoilF M V.F rid).1) (V.setF (spoilF M V.F rid).2, Tp) :=
  seq_adv_pure (c := .spoil rid) trivial rfl k

theorem seq_judge {i : G.H} {n : ℕ} {o} (hf : Fair M V (.inl (.inr (.judge i n o)))) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (adv (.judge i n o) >>= k) (V, Tp) =
      lawWith (inner X M mode) (k ()) (V.setF (judgeF M V.F i n o), Tp) :=
  seq_adv_pure (c := .judge i n o) hf rfl k

theorem fair_fail (i : G.H) (n : ℕ) : Fair M V (.inl (.inr (.judge i n none))) := trivial

theorem seq_fix (t : G.Program → G.Dg → G.Sets → G.Stream) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (adv (.fix t) >>= k) (V, Tp) =
      lawWith (inner X M mode) (k ()) (V.setF { V.F with known := some (V.F.known.getD t) }, Tp) :=
  seq_adv_pure (c := .fix t) trivial rfl k

theorem run_hash (z : G.Hash) : lawWith (inner X M mode) (adv (.hash z)) (V, Tp) =
    (tape X (.hash z) Tp).map fun r => (r.1, V, r.2) := by
  rw [run_adv (c := .hash z) trivial, adversary, lift_map, lift_call, lawWith_map, lawWith_call, PMF.map_comp]; rfl

/-- A party enters a round. -/
theorem seq_enter {i : G.H} {n r : ℕ} {rid : G.Dg} {B : G.Record} {x : G.Priv} {f : G.Read → G.Entry}
    (hs : V.F.stand i n = .going rid r) (hf : V.F.entry i n = some f) (hB : V.F.records rid = some B) (hx : B.priv i = some x)
    (hc : i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1) (e offset : G.Replies)
    (k : G.Replies → Plays G β) :
    lawWith (inner X M mode) (adv (.enter i n e offset) >>= k) (V, Tp) = (unif G.Replies).bind fun u =>
      let o := B.enter (V.F.streams B.req.prog rid) x i r (B.extend i r e)
        (f (B.req.prog.early i (Program.held i (V.F.streams B.req.prog rid)))) offset u
      lawWith (inner X M mode) (k o.1) (V.setF { V.F.note rid o.2 with
        stand := put V.F.stand i n (.going rid (r + 1)), entry := put V.F.entry i n none }, Tp) := by
  rw [lawWith_seq, run_adv (c := .enter i n e offset) trivial]
  simp only [adversary, hs, hf, hB, hx, if_pos hc, lift_map, lift_sample, lawWith_map, lawWith_sample, PMF.map_comp,
    PMF.bind_map]
  rfl

/-- A call of `enter` that changes nothing: an outsider, or a round after the last one that a preparer enters. -/
theorem seq_enter_void {i : G.H} {n r : ℕ} {rid : G.Dg} {B : G.Record} (hs : V.F.stand i n = .going rid r)
    (hB : V.F.records rid = some B) (hc : ¬ (i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1))
    (e offset : G.Replies) (k : G.Replies → Plays G β) :
    lawWith (inner X M mode) (adv (.enter i n e offset) >>= k) (V, Tp) = lawWith (inner X M mode) (k 0) (V, Tp) := by
  refine seq_adv_pure (c := .enter i n e offset) (F := V.F) trivial ?_ k
  cases hf : V.F.entry i n <;> simp only [adversary, hs, hf, hB]
  split
  · rw [if_neg hc]
  · rfl

/-! ## Calls of honest parties -/

/-- Each record has its pin. -/
def Pinned (V : Vault G) : Prop := ∀ rid, (V.F.records rid).isSome → (V.pin rid).isSome

theorem Inv.pinned {m : Mid G} {Γ pend} (hs : Inv X M m Γ pend) : Pinned m.2.1 := fun rid h => by
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨T, -, k⟩ := hs.name rid B hB
  rw [k.pin]; rfl

/-- A call of an honest party other than a draw. -/
theorem run_usr {c : G.User} (hc : ∀ i, c ≠ .draw i) : lawWith (inner X M mode) (usr c) (V, Tp) =
    (lawWith (tape X) (lift (user X c V.F)) Tp).map fun r => (r.1.1, { V with
      F := r.1.2
      pin := fun rid => (V.pin rid).or ((r.1.2.records rid).map fun B => (M B.req.prog).rest (r.1.2.streams B.req.prog rid)) }, r.2) := by
  rw [law_usr, inner_eq]
  cases c with
  | draw i => exact absurd rfl (hc i)
  | _ => rw [or_fair (by trivial), vault₀, lawWith_map, PMF.map_comp]; rfl; all_goals exact fun _ h => nomatch h

theorem pin_same (hp : Pinned V) {F : G.Func} (e : F.records = V.F.records) :
    (fun rid => (V.pin rid).or ((F.records rid).map fun B => (M B.req.prog).rest (F.streams B.req.prog rid))) = V.pin := by
  funext rid
  cases h : V.pin rid with
  | some a => rfl
  | none =>
    cases hr : V.F.records rid with
    | none => rw [e, hr]; rfl
    | some B => have := hp rid (by rw [hr]; rfl); rw [h] at this; cases this

/-- A call of an honest party that is answered at once and keeps the records. -/
theorem seq_usr_pure (hp : Pinned V) {c : G.User} (hc : ∀ i, c ≠ .draw i) {a : User.Ans G c} {F : G.Func}
    (e : user X c V.F = pure (a, F)) (e' : F.records = V.F.records) (k : User.Ans G c → Plays G β) :
    lawWith (inner X M mode) (usr c >>= k) (V, Tp) = lawWith (inner X M mode) (k a) (V.setF F, Tp) := by
  rw [lawWith_seq, run_usr hc, e, lift_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  simp only [pin_same hp e']

theorem seq_give (hp : Pinned V) (i : G.H) (n : ℕ) (f : G.Read → G.Entry) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (usr (.give i n f) >>= k) (V, Tp) =
      lawWith (inner X M mode) (k ()) (V.setF { V.F with entry := put V.F.entry i n (some f) }, Tp) :=
  seq_usr_pure hp (c := .give i n f) (fun _ h => nomatch h) rfl rfl k

theorem run_draw (i : G.H) : lawWith (inner X M mode) (usr (.draw i)) (V, Tp) =
    if i ∉ G.corrupt ∧ V.F.known.isSome then (tape X (.salt (V.F.store.at none)) Tp).map fun r => (some r.1, V.setF { V.F with
      count := update V.F.count i (V.F.count i + 1), salt := update V.F.salt i (some r.1)
      stood := update V.F.stood i V.F.store }, r.2)
    else .pure (none, V, Tp) := by
  rw [law_usr, inner_eq, or_fair (by trivial), vault₀]
  split
  · rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rw [lawWith_pure, PMF.pure_map]

/-! ## Calls of the helper -/

/-- The values that the helper reveals in the mode `true`. -/
def revealed (V : Vault G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) : G.Msg := fun y =>
  match V.F.records rid with
  | some B => if h : y ∈ S ∧ ∃ j x, B.priv j = some x then actual B.req.prog (V.world rid B) (privs B h.2) v z y else 0
  | none => 0

theorem revealed_eq {rid : G.Dg} {B : G.Record} (hB : V.F.records rid = some B) (h : ∃ j x, B.priv j = some x)
    {S : Finset G.Spot} {y : G.Spot} (hy : y ∈ S) (v : G.Seen) (z : ℕ → G.K.Λ) :
    revealed V rid S v z y = actual B.req.prog (V.world rid B) (privs B h) v z y := by
  simp only [revealed, hB]; rw [dif_pos ⟨hy, h⟩]

theorem revealed_not {rid : G.Dg} {S : Finset G.Spot} {y : G.Spot} (hy : y ∉ S) (v : G.Seen) (z : ℕ → G.K.Λ) :
    revealed V rid S v z y = 0 := by
  simp only [revealed]
  split
  · rw [dif_neg fun k => hy k.1]
  · rfl

/-- The helper's state after it has revealed. -/
def Vault.told (V : Vault G) (T : Tb G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) (ask : Finset G.Place) :
    Vault G := V.shown rid S v z ask (revealed V rid S v z) fun b => T (.coin rid b (revealed V rid S v z (.coin b))) ≠ none

theorem run_reveal' (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) (ask : Finset G.Place) :
    lawWith (inner X M true) (help (.reveal rid S v z ask)) (V, Tp) = .pure (revealed V rid S v z,
      { V.told Tp.tab rid S v z ask with foul := V.foul ∨ ¬ Fair M V (.inr (.reveal rid S v z ask)) }, Tp) := by
  rw [law_help, inner_eq, vault₀]
  simp only [reveals, if_true, pure_bind, lawWith_call_seq, tape, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  have e : (fun b : Bool => if b = true then Tp.tab (.coin rid true (revealed V rid S v z (.coin true))) ≠ none
      else Tp.tab (.coin rid false (revealed V rid S v z (.coin false))) ≠ none) =
      fun b => Tp.tab (.coin rid b (revealed V rid S v z (.coin b))) ≠ none := by funext b; cases b <;> rfl
  rw [Vault.told, ← e]; rfl

theorem seq_reveal {rid : G.Dg} {S : Finset G.Spot} {v : G.Seen} {z : ℕ → G.K.Λ} {ask : Finset G.Place}
    (hf : Fair M V (.inr (.reveal rid S v z ask))) (k : G.Msg → Plays G β) :
    lawWith (inner X M true) (help (.reveal rid S v z ask) >>= k) (V, Tp) =
      lawWith (inner X M true) (k (revealed V rid S v z)) (V.told Tp.tab rid S v z ask, Tp) := by
  rw [lawWith_seq, run_reveal', or_fair hf, PMF.pure_bind]; rfl

theorem run_world {rid : G.Dg} {test : G.Stream → Prop} (hf : Fair M V (.inr (.world rid test))) :
    lawWith (inner X M mode) (help (.world rid test)) (V, Tp) = (given (unif G.Stream) (worlds M mode V rid test)).map
      fun a => (a, { V with opened := update V.opened rid (some a) }, Tp) := by
  rw [law_help, inner_eq, or_fair hf, vault₀, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl

/-- The tape after the mark. -/
def Tape.marks (Tp : Tape G) (t : Streams G) : Tape G :=
  if Tp.marked.isSome then Tp else { Tp with marked := some t, early := fun x => Tp.tab (.name x) ≠ none }

theorem seq_sides (t : G.Program → G.Dg → G.Sets → G.Side) (k : Unit → Plays G β) :
    lawWith (inner X M mode) (help (.sides t) >>= k) (V, Tp) = lawWith (inner X M mode) (k ())
      ({ V with kside := some (V.kside.getD t) }, Tp.marks ({ V with kside := some (V.kside.getD t) } : Vault G).streams) := by
  rw [lawWith_seq, law_help, inner_eq, or_fair (by trivial), vault₀]
  simp only [lawWith_map, lawWith_call, tape, PMF.pure_map, PMF.pure_bind]
  rfl

/-! ## Whole calls of the environment -/

section Whole
variable {m : Mid G} {γ : Type}

theorem mid_eq (c : G.Call) : mid X M true c m = onInner X M (front₀ X M c m.1) m.2 := rfl

theorem onInner_pure (a : β) (s : G.Sim) (w : Vault G × Tape G) : onInner X M (pure (a, s)) w = .pure (a, s, w) := by
  rw [onInner, lawWith_pure, PMF.pure_map]

theorem onInner_bind (p : Plays G γ) (k : γ → Plays G (β × G.Sim)) (w : Vault G × Tape G) :
    onInner X M (p >>= k) w = (lawWith (inner X M true) p w).bind fun r => onInner X M (k r.1) r.2 := by
  rw [onInner, lawWith_seq, PMF.map_bind]; rfl

theorem onInner_map (p : Plays G γ) (f : γ → β × G.Sim) (w : Vault G × Tape G) :
    onInner X M (f <$> p) w = (lawWith (inner X M true) p w).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [onInner, lawWith_map, PMF.map_comp]; rfl

theorem onInner_congr {p p' : Plays G (β × G.Sim)} {w w' : Vault G × Tape G}
    (e : lawWith (inner X M true) p w = lawWith (inner X M true) p' w') : onInner X M p w = onInner X M p' w' := by
  rw [onInner, e, onInner]

theorem mid_join (hp : Pinned m.2.1) (i : G.H) (n : ℕ) (y : G.Mac) (f : G.Read → G.Entry) :
    mid X M true (.join i n y f) m = onInner X M (simulator₀ X M (.join i n y) m.1)
      (m.2.1.setF { m.2.1.F with entry := put m.2.1.F.entry i n (some f) }, m.2.2) :=
  onInner_congr (seq_give hp i n f _)

theorem mid_reply (hp : Pinned m.2.1) (i : G.H) (n : ℕ) (e : G.Str) (y : G.Entry) :
    mid X M true (.reply i n e y) m = onInner X M (simulator₀ X M (.reply i n e) m.1)
      (m.2.1.setF { m.2.1.F with entry := put m.2.1.F.entry i n (some fun _ => y) }, m.2.2) :=
  onInner_congr (seq_give hp i n _ _)

theorem mid_verdict (i : G.H) (n : ℕ) (y : G.Ver) :
    mid X M true (.verdict i n y) m = onInner X M (plain (simulator X M (.verdict i n y) m.1)) m.2 := by
  rw [mid_eq, ← acts_via]; rfl

theorem mid_aside (i : G.H) (n : ℕ) (p : G.Place) (y) :
    mid X M true (.aside i n p y) m = onInner X M (plain (simulator X M (.aside i n p y) m.1)) m.2 := by
  rw [mid_eq, ← acts_via]; rfl

theorem mid_hash (z : G.Hash) : mid X M true (.hash z) m = (tape X (.hash z) m.2.2).map fun r => (r.1, m.1, m.2.1, r.2) := by
  have e : front₀ X M (.hash z) m.1 = (·, m.1) <$> adv (.hash z) := rfl
  rw [mid_eq, e, onInner_map, run_hash, PMF.map_comp]; rfl

theorem mid_fix (k : G.Program → G.Table) : mid X M true (.fix k) m =
    let V : Vault G := { m.2.1 with
      F := { m.2.1.F with known := some (m.2.1.F.known.getD fun P => (k P).src) }
      kside := some (m.2.1.kside.getD fun P => (k P).side) }
    .pure ((), { m.1 with known := some (m.1.known.getD k) }, V, m.2.2.marks V.streams) := by
  have e : front₀ X M (.fix k) m.1 = adv (.fix fun P => (k P).src) >>= fun _ => help (.sides fun P => (k P).side) >>= fun _ =>
      pure ((), { m.1 with known := some (m.1.known.getD k) }) := rfl
  rw [mid_eq, e, onInner_congr (seq_fix _ _), onInner_congr (seq_sides _ _), onInner_pure]

theorem mid_usr {c : G.Call} {d : G.User} {f : User.Ans G d → Call.Ans G c}
    (e : front₀ X M c m.1 = (fun a => (f a, m.1)) <$> usr d) :
    mid X M true c m = (lawWith (inner X M true) (usr d) m.2).map fun r => (f r.1, m.1, r.2) := by
  rw [mid_eq, e, onInner_map]

theorem mid_usr_pure (hp : Pinned m.2.1) {c : G.Call} {d : G.User} {f : User.Ans G d → Call.Ans G c}
    (e : front₀ X M c m.1 = (fun a => (f a, m.1)) <$> usr d) (hd : ∀ i, d ≠ .draw i) {a : User.Ans G d} {F : G.Func}
    (e₁ : user X d m.2.1.F = pure (a, F)) (e₂ : F.records = m.2.1.F.records) :
    mid X M true c m = .pure (f a, m.1, m.2.1.setF F, m.2.2) := by
  rw [mid_eq, e, ← bind_pure_comp, onInner_congr (seq_usr_pure hp hd e₁ e₂ _), onInner_pure]

theorem mid_store (hp : Pinned m.2.1) (s l v y) : mid X M true (.store s l v y) m =
    .pure ((), m.1, m.2.1.setF { m.2.1.F with store := m.2.1.F.store.put s l v y }, m.2.2) :=
  mid_usr_pure hp (c := .store s l v y) (d := .store s l v y) (f := id) rfl (fun _ h => nomatch h) rfl rfl

theorem mid_result (hp : Pinned m.2.1) (i : G.H) (n : ℕ) : mid X M true (.result i n) m =
    .pure (match m.2.1.F.stand i n with | .passed out => some out | _ => none, m) :=
  mid_usr_pure hp (c := .result i n) (d := .result i n) (f := id) rfl (fun _ h => nomatch h) rfl rfl

theorem mid_peek (hp : Pinned m.2.1) (i : G.H) (n : ℕ) (late : Bool) : mid X M true (.peek i n late) m =
    .pure ((m.2.1.F.went i n).bind fun y =>
      let t := Program.held i (m.2.1.F.streams y.1 y.2)
      if late then (if ∃ B, m.2.1.F.records y.2 = some B ∧ B.first.isSome then some (y.1.late i t) else none)
      else some (y.1.early i t), m) :=
  mid_usr_pure hp (c := .peek i n late) (d := .peek i n late) (f := id) rfl (fun _ h => nomatch h) rfl rfl

theorem mid_draw (i : G.H) : mid X M true (.draw i) m =
    if i ∉ G.corrupt ∧ m.2.1.F.known.isSome then (tape X (.salt (m.2.1.F.store.at none)) m.2.2).map fun r =>
      (some r.1, m.1, m.2.1.setF { m.2.1.F with
        count := update m.2.1.F.count i (m.2.1.F.count i + 1), salt := update m.2.1.F.salt i (some r.1)
        stood := update m.2.1.F.stood i m.2.1.F.store }, r.2)
    else .pure (none, m) := by
  rw [mid_usr (d := .draw i) (f := id) rfl, run_draw]
  split
  · rw [PMF.map_comp]; rfl
  · rw [PMF.pure_map]; rfl

theorem mid_start (i : G.H) (x : G.Name) (priv : G.Priv) : mid X M true (.start i x priv) m =
    (lawWith (inner X M true) (usr (.start i x priv)) m.2).bind fun r =>
      match r.1 with
      | none => .pure (none, m.1, r.2)
      | some (rid, n) => (onInner X M (plain (simulator X M (.started i n x rid) m.1)) r.2).map
          fun o => (some (rid, o.1), o.2) := by
  have e : front₀ X M (.start i x priv) m.1 = usr (.start i x priv) >>= fun a => match a with
      | none => pure (none, m.1)
      | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> plain (simulator X M (.started i n x rid) m.1) := by
    show (front X M (.start i x priv) m.1).via (fun d => (call (Sum.inl d) : Plays G _)) = _
    rw [front, via_bind, via_call]
    refine congrArg _ (funext fun a => ?_)
    rcases a with _ | ⟨rid, n⟩
    · rfl
    · show Prog.via _ (_ <$> _) = _
      rw [via_map, acts_via]
  rw [mid_eq, e, onInner_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨_ | ⟨rid, n⟩, w⟩
  · exact onInner_pure _ _ _
  · show onInner X M (_ <$> _) _ = _
    rw [onInner_map]
    show _ = PMF.map _ (PMF.map _ _)
    rw [PMF.map_comp]; rfl

variable {R : G.Real × Tape G}

theorem onTape_pure (a : β) (s : G.Real) (T : Tape G) : onTape X (pure (a, s)) T = .pure (a, s, T) := by
  rw [onTape, lift_pure, lawWith_pure, PMF.pure_map]

theorem onTape_bind (p : Prog G.Hash (Hash.Ans G) γ) (k : γ → Prog G.Hash (Hash.Ans G) (β × G.Real)) (T : Tape G) :
    onTape X (p >>= k) T = (lawWith (tape X) (lift p) T).bind fun r => onTape X (k r.1) r.2 := by
  rw [onTape, lift_bind, lawWith_seq, PMF.map_bind]; rfl

theorem onTape_map (p : Prog G.Hash (Hash.Ans G) γ) (f : γ → β × G.Real) (T : Tape G) :
    onTape X (f <$> p) T = (lawWith (tape X) (lift p) T).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [onTape, lift_map, lawWith_map, PMF.map_comp]; rfl

/-- All calls but a draw and the naming of streams run the engine's own code. -/
theorem real_eq {c : G.Call} (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ k, c ≠ .fix k) : realHost X c R = onTape X (engine X c R.1) R.2 := by
  cases c with
  | draw i => exact absurd rfl (h₁ i)
  | fix k => exact absurd rfl (h₂ k)
  | _ => rfl

theorem real_hash (z : G.Hash) : realHost X (.hash z) R = (tape X (.hash z) R.2).map fun r => (r.1, R.1, r.2) := by
  rw [real_eq (c := .hash z) (fun _ h => nomatch h) (fun _ h => nomatch h), engine, onTape_map, lift_call, lawWith_call]

theorem real_draw (i : G.H) : realHost X (.draw i) R =
    if i ∉ G.corrupt ∧ R.1.known.isSome then (tape X (.salt (R.1.store.at none)) R.2).map fun r => (some r.1, { R.1 with
      count := update R.1.count i (R.1.count i + 1), salt := update R.1.salt i (some r.1)
      stood := update R.1.stood i R.1.store }, r.2)
    else .pure (none, R) := by
  rw [realHost, under, engine₀]
  split
  · rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rw [lawWith_pure, PMF.pure_map]

theorem real_fix (k : G.Program → G.Table) : realHost X (.fix k) R =
    let s : G.Real := { R.1 with known := some (R.1.known.getD k) }
    .pure ((), s, R.2.marks fun P => ((s.table P).src, (s.table P).side)) := by
  have e : engine₀ X (.fix k) R.1 = call (Low.mark fun P => (Real.table { R.1 with known := some (R.1.known.getD k) } P |>.src,
      Real.table { R.1 with known := some (R.1.known.getD k) } P |>.side)) >>= fun _ =>
      pure ((), { R.1 with known := some (R.1.known.getD k) }) := rfl
  rw [realHost, under, e, lawWith_call_seq, tape, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl

theorem realOf_table (m : Mid G) (Γ : Ghost G) (u : G.Table) : (realOf m Γ u).1.table = tbl m u := rfl
end Whole

end SeedEngine.Proof.Game
