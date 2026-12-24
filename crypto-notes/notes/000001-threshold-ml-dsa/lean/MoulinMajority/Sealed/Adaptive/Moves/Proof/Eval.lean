import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Eval
/-! # The service at a fixed table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

/-! ## The chest, over any private oracles -/
theorem locked_ind {m : Type → Type 1} (P : (γ : Type) → m γ → Prop) {a : (x : Spot G) → m x.Ans} {k : Dig} (h : ∀ v, P _ (a (.keyed k v))) (o R) (u : Keyed G) :
    P _ (locked a k o R u) := by
  cases u
  exacts [h (.run ..), h (.echo ..), h (.mark ..)]
theorem Vault.ask_ind {m : Type → Type 1} (k : Vault G) (P : (γ : Type) → m γ → Prop) {rd : (c : Cell G) → m c.Ans} (h : ∀ c, P _ (rd c))
    {rest : (x : Spot G) → m x.Ans} (x) (r : P _ (rest x)) : P _ (k.ask rd rest x) := by
  cases x with
  | draw y s => rw [Vault.ask]; cases k.fallen.find? _; exacts [r, h (.drawn ..)]
  | nonce y i n => rw [Vault.ask]; cases k.draws.find? _; exacts [r, by dsimp only [Option.elim]; split; exacts [h (.nonce ..), h (.beside _ _ (.nonce ..))]]
  | secret y i n => rw [Vault.ask]; cases k.draws.find? _; exacts [r, by dsimp only [Option.elim]; split; exacts [h (.secret ..), h (.beside _ _ (.secret ..))]]
  | seeds y th n => rw [Vault.ask]; cases k.draws.find? _; exacts [r, by dsimp only [Option.elim]; split; exacts [h (.seeds ..), h (.beside _ _ (.seeds ..))]]
  | _ => exact r
namespace Chest
variable {m : Type → Type 1} [Monad m] (W : Gear G) (s : Chest G) {rd : (c : Cell G) → m c.Ans} {rx : (c : Extra G) → m c.Ans}
/-- The use of a name adds to the names in use and to the ciphertexts that were taken, and to nothing else. -/
theorem enter_eq (i j o) : ∃ n t, s.enter W i j o = { s with named := s.named ++ n, ring.tried := s.ring.tried ++ t } := by
  cases o with
  | none => exact ⟨[], [], by simp [enter]⟩
  | some h =>
    rw [enter]; split
    exacts [⟨[], [], by simp⟩, ⟨_, _, rfl⟩]
theorem judge_eq (i j h rid) : ∃ a b, (s.judge i j h rid).2 = { s with truth := s.truth ++ a, offs := b ++ s.offs } := by
  unfold judge; dsimp only; split
  exacts [⟨_, [], rfl⟩, ⟨[], [(rid, pairOf i j, h)], by simp⟩]
/-- The record of the name o, once it is in use. -/
def found (i j : Party G) (o : Option (Handle G)) : Option (Named G) :=
  o.bind fun h => (s.enter W i j o).named.find? fun z => (z.i, z.j, z.h) = (i, j, h)
theorem under_eq (hid pub i j o R u) : s.under W rd rx hid pub i j o R u = (s.found W i j o).elim (s.own rd rx hid o R u) fun z =>
    if z.hidden then s.own rd rx hid o R u else value rx z >>= fun y => locked pub y o R u := by
  unfold under found; split <;> simp only [*, Option.elim]
theorem padded_eq (i j o R rid x) : s.padded W rx i j o R rid x = (s.found W i j o).elim (s.late rx o rid x (marks o R x.1 x.2)) fun z =>
    if z.hidden then s.late rx o rid x (marks o R x.1 x.2) else value rx z >>= fun y => s.more rx (.pad y rid (marks o R x.1 x.2)) := by
  unfold padded found; dsimp only; split <;> simp only [*, Option.elim]
omit [Monad m] in
/-- An honest call and a call with its labels read one private value. -/
theorem ownAt_locked (hid o R) (u : Keyed G) : locked (fun | .keyed _ v => s.ownAt rd rx hid o u.pair v | x => rd (.base x)) 0 o R u = s.own rd rx hid o R u := by
  cases u with
  | run => rfl
  | echo a b v e => exact congrArg (β := m Mac) (fun x : Party G × Party G => rx (.echo o x.1 x.2 (marks o R a b) v e)) (facing_marks ..)
  | mark l a b v => exact congrArg (β := m Mark) (fun x : Party G × Party G => rx (.mark o l x.1 x.2 (nums o R a b) v)) (facing_nums ..)
theorem enter_known {i j : Party G} {h} (k : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)) : s.enter W i j (some h) = s := if_pos k
theorem enter_has (i j : Party G) (h) : ∃ z ∈ (s.enter W i j (some h)).named, (z.i, z.j, z.h) = (i, j, h) := by
  rw [enter]; split
  exacts [‹_›, ⟨_, List.mem_append_right _ (.head _), rfl⟩]
theorem enter_enter (i j o) : (s.enter W i j o).enter W i j o = s.enter W i j o := by
  cases o
  exacts [rfl, enter_known W _ (s.enter_has W ..)]
theorem found_enter (i j o) : (s.enter W i j o).found W i j o = s.found W i j o := by rw [found, enter_enter]; rfl
variable (P : (γ : Type) → m γ → Prop) (h : ∀ c, P _ (rd c)) (h' : ∀ c, P _ (rx c))
include h h' in
omit [Monad m] in
theorem own_ind (hid o R u) : P _ (s.own rd rx hid o R u) := by
  cases u
  exacts [by rw [own]; split; exacts [h (.key ..), h' (.run ..)], h' (.echo ..), h' (.mark ..)]
include h h' in
omit [Monad m] in
theorem ownAt_ind (hid o p u) : P _ (s.ownAt rd rx hid o p u) := by
  cases u
  exacts [by rw [ownAt]; split; exacts [h (.key ..), h' (.run ..)], h' (.echo ..), h' (.mark ..)]
include h' in
theorem late_ind (ret : ∀ γ a, P γ (pure a)) (o rid x n) : P _ (s.late rx o rid x n) := by
  rw [late]; cases s.lates.lookup _
  exacts [h' (.pad ..), ret _ _]
include h' in
omit [Monad m] in
theorem read_ind (x) : P _ (read rx x) := by
  obtain ⟨k | n, y⟩ := x
  exacts [h' (.base (.half ..)), h' (.table ..)]
include h h' in
/-- The chest answers a call by one read of a private oracle or by a value that it holds, or passes it on. -/
theorem ask_ind (ret : ∀ γ a, P γ (pure a)) (hid) {rest : (x : Spot G) → m x.Ans} (x) (k : P _ (rest x)) : P _ (s.ask rd rx hid rest x) := by
  refine Vault.ask_ind s.vault P h x ?_
  split
  · cases s.route _
    exacts [k, s.ownAt_ind P h h' ..]
  · cases s.flows.lookup _
    exacts [k, ret _ _]
  · exact k
include h' in
theorem more_ind (ret : ∀ γ a, P γ (pure a)) (x) : P _ (s.more rx x) := by
  cases x with
  | context => exact h' (.base (.context ..))
  | half => exact read_ind P h' _
  | coins =>
    rw [more]; cases s.vault.draws.find? _
    exacts [h' (.base (.coins ..)), by dsimp only [Option.elim]; split; exacts [h' (.coins ..), h' (.beside _ _ (.coins ..))]]
  | pad =>
    rw [more]; cases s.route _
    exacts [h' (.base (.pad ..)), s.late_ind P h' ret ..]
  | source =>
    rw [more]; cases s.wides.lookup _
    exacts [h' (.base (.source _)), ret _ _]
  | wide =>
    rw [more]; cases s.wides.find? _
    exacts [h' (.base (.wide _)), ret _ _]
end Chest

/-! ## A fixed table -/
abbrev Tbl (G : Setup) := (z : (Cell G ⊕ Extra G) ⊕ Ora) → Below G z
variable (W : Gear G) (g : Tbl G) (guard hid ideal : Bool) (i : Party G) (κ : Ring G) (s : Mid G)
/-- The value of a cell. -/
abbrev Tbl.cell (c : Cell G) : c.Ans := g (.inl (.inl c))
abbrev Tbl.extra (c : Extra G) : c.Ans := g (.inl (.inr c))
@[simp] theorem eval_look (c : Cell G) : eval g (look c) = g.cell c := rfl
@[simp] theorem eval_peek (c : Extra G) : eval g (peek c) = g.extra c := rfl
theorem noDraw_look (c : Cell G) : NoDraw (look c) := fun _ => trivial
theorem noDraw_peek (c : Extra G) : NoDraw (peek c) := fun _ => trivial
theorem noDraw_read (x) : NoDraw (Chest.read (G := G) peek x) := Chest.read_ind (m := Low G) (fun _ p => NoDraw p) noDraw_peek x
theorem noDraw_value (z : Named G) : NoDraw (Chest.value peek z) := Hop.noDraw_bind (noDraw_read _) fun _ => Hop.noDraw_bind (noDraw_read _) fun _ => trivial
section
variable (k : Chest G)
theorem noDraw_own (o R u) : NoDraw (k.own look peek hid o R u) := k.own_ind (m := Low G) (fun _ p => NoDraw p) noDraw_look noDraw_peek ..
theorem noDraw_chest {rest : (x : Spot G) → Low G x.Ans} (x) (h : NoDraw (rest x)) : NoDraw (k.ask look peek hid rest x) :=
  k.ask_ind (m := Low G) (fun _ p => NoDraw p) noDraw_look noDraw_peek (fun _ _ => trivial) hid x h
theorem noDraw_more (x) : NoDraw (k.more peek x) := k.more_ind (m := Low G) (fun _ p => NoDraw p) noDraw_peek (fun _ _ => trivial) x
theorem noDraw_late (o rid x n) : NoDraw (k.late peek o rid x n) := k.late_ind (m := Low G) (fun _ p => NoDraw p) noDraw_peek (fun _ _ => trivial) ..
theorem noDraw_under {pub : (x : Spot G) → Low G x.Ans} (h : ∀ x, NoDraw (pub x)) (j o R u) : NoDraw (k.under W look peek hid pub i j o R u) := by
  rw [Chest.under_eq]; cases k.found W i j o
  exacts [noDraw_own .., noDraw_ite (noDraw_own ..) (Hop.noDraw_bind (noDraw_value _) fun _ => locked_ind (m := Low G) (fun _ p => NoDraw p) (fun _ => h _) ..)]
theorem noDraw_padded (j o R rid x) : NoDraw (k.padded W peek i j o R rid x) := by
  rw [Chest.padded_eq]; cases k.found W i j o
  exacts [noDraw_late .., noDraw_ite (noDraw_late ..) (Hop.noDraw_bind (noDraw_value _) fun _ => noDraw_more _ (.pad ..))]
theorem noDraw_send (u t j) : NoDraw (k.send W peek i u t j) := by
  unfold Chest.send; cases k.sends.lookup _
  exacts [Hop.noDraw_map _ (noDraw_peek _), trivial]
/-- The value of a point of the PRF or of a table, and the key behind a name. -/
def Tbl.point (x : PairPoint) : Stream := eval g (Chest.read peek x)
def Tbl.value (z : Named G) : Dig := joined (g.point z.mine) (g.point z.theirs)
theorem eval_value (z : Named G) : eval g (Chest.value peek z) = g.value z := (eval_bind ..).trans (eval_bind ..)
/-- The ciphertext and the secret that party i forms for j on the draw u, where x are the seeds of all keys. -/
def Tbl.capsule (x : Party G → Dig) (u : Source) (t : Deal G) (j : Party G) : Ct × Short := encaps W (publicKeys W x j) (g.extra (.coins i u t j))
/-- The chest after a new ciphertext. -/
def Chest.posted (u : Source) (t : Deal G) (j : Party G) : Chest G := let y := g.capsule W i k.ring.seeds u t j
  if j ∈ k.vault.fallen then { k with sends := ((i, u, t, j), y.1) :: k.sends, kept := k.kept ++ [((i, j, y.1), .inr (List.ofFn y.2))] } else { k with
    sends := ((i, u, t, j), y.1) :: k.sends, kept := k.kept ++ [((i, j, y.1), .inl k.ring.made.length)]
    ring.made := k.ring.made ++ [⟨i, j, List.ofFn y.1, List.ofFn y.2, List.ofFn (g.extra (.coins i u t j))⟩] }
theorem eval_send (u t j) : eval g (k.send W peek i u t j) =
    (k.sends.lookup (i, u, t, j)).elim ((g.capsule W i k.ring.seeds u t j).1, k.posted W g i u t j) (·, k) := by
  unfold Chest.send; cases k.sends.lookup _ <;> rfl
theorem posted_eq (u t j) : ∃ a b, k.posted W g i u t j =
    { k with sends := ((i, u, t, j), (g.capsule W i k.ring.seeds u t j).1) :: k.sends, kept := k.kept ++ a, ring.made := k.ring.made ++ b } := by
  unfold Chest.posted; dsimp only; split
  exacts [⟨_, [], by rw [List.append_nil]⟩, ⟨_, _, rfl⟩]
/-- Each ciphertext in the log is that of its draw. -/
def Chest.Posted : Prop := ∀ z ∈ k.sends, z.2 = (g.capsule W z.1.1 k.ring.seeds z.1.2.1 z.1.2.2.1 z.1.2.2.2).1
theorem Chest.Posted.send {W g k} (h : Chest.Posted W g k) (i : Party G) (u t j) :
    (eval g (k.send W peek i u t j)).1 = (g.capsule W i k.ring.seeds u t j).1 ∧ (eval g (k.send W peek i u t j)).2.Posted W g := by
  rw [eval_send]; cases e : k.sends.lookup (i, u, t, j) with
  | none =>
    obtain ⟨a, b, e'⟩ := posted_eq W g i k u t j
    exact ⟨rfl, by rw [Option.elim, e']; exact fun z m => (List.mem_cons.1 m).elim (fun e => by rw [e]) (h z)⟩
  | some c =>
    obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
    exact ⟨h ((i, u, t, j), c) (by rw [e']; simp), h⟩
/-- The vault after the fall of party j. -/
def fellAt (k : Vault G) (j : Party G) : Vault G := { k with
  fallen := k.fallen ++ [j]
  draws := k.draws ++ (k.sources.filter (·.1 = j)).map fun x => ⟨j, x.2, g.cell (.drawn j x.2), g.cell (.secret j x.2)⟩ }
theorem eval_vault (k : Vault G) (j) : eval g (k.fell look j) = fellAt g k j := by
  unfold Vault.fell; rw [eval_bind, eval_mapM]; rfl
theorem noDraw_vault (k : Vault G) (j) : NoDraw (k.fell look j) :=
  Hop.noDraw_bind (noDraw_mapM (fun _ => by exact fun _ _ => trivial) _) fun _ => trivial
/-- The streams and late pads that the fall of j sets under the keys of a name, where role gives the new parties. -/
def Tbl.flows (role : Dig → Finset (Party G)) (j : Party G) (ref : Dig → Party G → PairStreams × PairStreams) (x : Dig × Party G × Option (Handle G) × Bool) :
    List (((Dig × Labels G) × PairStreams) × (Option (Handle G) × Dig × (Party G × Party G) × Labels G) × Pad) :=
  let h := x.2.2.1; let R := role x.1; let y := g.extra (.run h x.1 (pairOf j x.2.1) (rising h R (pairOf j x.2.1))); let r := ref x.1 x.2.1
  let d : PairStreams × PairStreams := if x.2.2.2 then 0 else (g.extra (.off h x.1 j x.2.1), g.extra (.off h x.1 x.2.1 j))
  [((j, x.2.1), r.1 + d.1), ((x.2.1, j), r.2 + d.2)].map fun z => let n := marks h R z.1.1 z.1.2
    (((y, nums h R z.1.1 z.1.2), update z.2 .online (g.extra (.pad h x.1 z.1.1 z.1.2 n))), ((h, x.1, z.1, n), z.2 .online))
/-- The chest after the fall of party j. -/
def Chest.fellAt (j : Party G) (ref : Dig → Party G → PairStreams × PairStreams) (wide : Source → Dig → Fin 4 → Stream) : Chest G := { k with
  vault := Moves.fellAt g k.vault j
  ring := { k.ring with
    down := k.ring.down ++ [j]
    shown := k.ring.shown ++ (List.range k.ring.made.length).filter fun n => n ∉ k.ring.shown ∧ ∃ c ∈ k.ring.made[n]?, c.sender = j ∨ c.host = j }
  opened := k.opened ++ (k.named.filter fun z => z.hidden ∧ (k.mate j (pairOf z.i z.j)).isSome).map fun z => ((pairOf z.i z.j, z.h), g.value z)
  flows := k.flows ++ ((k.flowing j).map (g.flows k.role j ref)).flatten.map (·.1)
  lates := k.lates ++ ((k.flowing j).map (g.flows k.role j ref)).flatten.map (·.2)
  wides := k.wides ++ if hid then (k.asked.filter (·.1 = j)).map fun x => (g.cell (.seeds j x.2.1 x.2.2) 0, g.extra (.source j x.2.1 x.2.2), wide x.2.1 x.2.2) else [] }
theorem eval_fell (j) (ref : Dig → Party G → Low G _) (wide : Source → Dig → Low G _) : eval g (k.fell look peek hid j ref wide) =
    k.fellAt g hid j (fun rid a => eval g (ref rid a)) fun u th => eval g (wide u th) := by
  have e₁ (z : Named G) : eval g (((pairOf z.i z.j, z.h), ·) <$> Chest.value peek z) = ((pairOf z.i z.j, z.h), g.value z) := by rw [eval_map, eval_value]
  unfold Chest.fell Chest.fellAt
  rw [eval_bind, eval_mapM, eval_bind, eval_mapM]
  simp only [e₁]
  rw [List.map_congr_left (g := g.flows k.role j fun rid a => eval g (ref rid a)) fun ⟨_, _, _, b⟩ _ => by cases b <;> simp only [eval_bind] <;> rfl]
  cases hid
  · exact (eval_bind ..).trans ((eval_bind ..).trans (by rw [eval_vault]; rfl))
  · simp only [if_true, eval_bind, eval_mapM, eval_vault]; rfl
theorem noDraw_fell (j) {ref : Dig → Party G → Low G _} {wide : Source → Dig → Low G _} (h : ∀ rid a, NoDraw (ref rid a)) (h' : ∀ u th, NoDraw (wide u th)) :
    NoDraw (k.fell look peek hid j ref wide) := by
  refine Hop.noDraw_bind (noDraw_mapM (fun _ => Hop.noDraw_map _ (noDraw_value _)) _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun ⟨_, _, _, b⟩ =>
    Hop.noDraw_bind (noDraw_peek _) fun _ => Hop.noDraw_bind (h ..) fun _ => by cases b; exacts [fun _ _ _ _ => trivial, fun _ _ => trivial]) _) fun _ => ?_
  cases hid
  · exact Hop.noDraw_bind (p := pure []) trivial fun _ => Hop.noDraw_bind (noDraw_vault ..) fun _ => trivial
  · exact Hop.noDraw_bind (noDraw_mapM (fun _ => Hop.noDraw_bind (noDraw_look _) fun _ => Hop.noDraw_bind (noDraw_peek _) fun _ => Hop.noDraw_bind (h' ..) fun _ => by exact trivial) _) fun _ =>
      Hop.noDraw_bind (noDraw_vault ..) fun _ => trivial
end
/-- The value under a key, a tag, an echo tag and a run key. -/
def Mid.usingAt (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (u : Keyed G) : u.Ans := eval g (s.using W hid i j o R u)
def Mid.markAt (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark := eval g (s.mark W i κ l j out v)
def Mid.echoAt (j : Party G) (out : Bool) (v : Dig) (e : Tagged) : Mac := eval g (s.echo W i κ j out v e)
def Mid.runAt (j : Party G) (h : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) : Dig := s.usingAt W g hid i j h R (.run rid (pairOf i j))
def Mid.padAt (j : Party G) (h : Option (Handle G)) (rid : Dig) (x : Party G × Party G) (R : Finset (Party G)) : Pad := eval g (s.toChest.padded W peek i j h R rid x)
theorem noDraw_using (j o R u) : NoDraw (s.using W hid i j o R u) := noDraw_under W hid i _ (fun x => noDraw_chest hid _ x (noDraw_look _)) ..
theorem noDraw_mark (l j out v) : NoDraw (s.mark W i κ l j out v) := noDraw_using W true i s j _ _ (.mark ..)
theorem noDraw_echo (j out v e) : NoDraw (s.echo W i κ j out v e) := noDraw_using W true i s j _ _ (.echo ..)
@[simp] theorem old_pure (a : α) : old κ (pure a) = pure a := rfl
@[simp] theorem old_want (x : Want G) : old κ (want x) = (wish (.old κ x) : Acts G x.Ans) := rfl
@[simp] theorem old_bind (p : Steps G α) (f : α → Steps G β) : old κ (p >>= f) = old κ p >>= fun a => old κ (f a) := Hop.via_bind ..
@[simp] theorem old_map (f : α → β) (p : Steps G α) : old κ (f <$> p) = f <$> old κ p := Hop.via_map ..
theorem old_mapM (f : α → Steps G β) (l : List α) : old κ (l.mapM f) = l.mapM fun a => old κ (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, old_bind, ih, old_pure]
theorem old_each {n : ℕ} (f : Fin n → Steps G β) : old κ (each n f) = each n fun a => old κ (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, old_bind, ih, old_pure]
section
variable [Bad]
/-- The value of a call of the oracle. -/
def Mid.askAt (x : Spot G) : x.Ans := eval g (s.answer W hid ideal x)
theorem noDraw_ask (x) : NoDraw (s.answer W hid ideal x) := by
  refine noDraw_chest hid _ x ?_
  split
  · split
    exacts [noDraw_ite trivial (noDraw_look _), noDraw_look _]
  · split
    exacts [noDraw_ite (Hop.noDraw_bind (noDraw_mark _ _ _ _ _ _ _ _) fun _ => noDraw_ite (noDraw_look _) (noDraw_look _)) (noDraw_look _), noDraw_look _]
  · exact noDraw_look _
theorem noDraw_close (l v S last m) : NoDraw (s.close W ideal i κ l v S last m) := by
  unfold Mid.close
  refine Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _ _ _ _) _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _ _ _ _) _) fun due => ?_
  have hs (s : Mid G) : Still (((others S i).zip due).mapM fun y =>
      if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) :=
    ⟨noDraw_mapM (fun y => by split <;> exact noDraw_look _) _⟩
  have pd (s : Mid G) : Still ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) :=
    ⟨by cases s.held.lookup (l, v, i); exacts [noDraw_look _, trivial]⟩
  have lk (c : Cell G) : Still (look c) := ⟨noDraw_look c⟩
  refine Still.out ?_
  dsimp only
  split_ifs
  all_goals repeat' first | exact .ret _ | exact hs _ | exact pd _ | exact (lk _).map _ | refine Still.bind ?_ fun _ => ?_
theorem noDraw_want (x : Want G) : NoDraw (s.want W guard hid ideal i κ x) := by
  cases x with
  | ora z => exact fun _ => trivial
  | hash | nonce => exact Hop.noDraw_map _ (noDraw_look _)
  | seeds => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_look _))
  | pub => exact Hop.noDraw_map _ (noDraw_ask ..)
  | runKey => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_using _ _ _ _ _ _ _ (.run ..)))
  | tag => exact Hop.noDraw_map _ (noDraw_echo _ _ _ _ _ _ _ _)
  | check => exact noDraw_ite (Hop.noDraw_map _ (noDraw_echo _ _ _ _ _ _ _ _)) trivial
  | close => exact noDraw_ite trivial (noDraw_close ..)
  | due => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mapM (fun _ => noDraw_mark _ _ _ _ _ _ _ _) _))
  | expects => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_mark _ _ _ _ _ _ _ _))
theorem noDraw_wish (x : Wish G) : NoDraw (s.wish W guard hid ideal i x) := by
  cases x with
  | old κ x => exact noDraw_want ..
  | cts => exact Hop.noDraw_map _ (noDraw_look _)
  | send => exact Hop.noDraw_map _ (noDraw_send ..)
  | flow =>
    exact noDraw_ite trivial (noDraw_ite (noDraw_ite (Hop.noDraw_map _ (noDraw_peek _)) fun _ _ => trivial)
      (Hop.noDraw_bind (noDraw_using _ _ _ _ _ _ _ (.run ..)) fun _ => Hop.noDraw_bind (noDraw_ask _ _ _ _ (.streams ..)) fun _ => Hop.noDraw_bind (noDraw_padded ..) fun _ => trivial))
  | wide => exact noDraw_ite trivial (Hop.noDraw_map _ (noDraw_ite (noDraw_peek _) fun _ _ _ => trivial))
  | context => exact Hop.noDraw_map _ (noDraw_peek _)

/-- The answer to one call, and the run of steps of party i. -/
def does (x : Wish G) (s : Mid G) : x.Ans × Mid G := eval g (s.wish W guard hid ideal i x)
def runs (p : Acts G α) (s : Mid G) : α × Mid G := eval g (p.serve (fun x s => s.wish W guard hid ideal i x) s)
@[simp] theorem runs_pure (a : α) : runs W g guard hid ideal i (pure a) s = (a, s) := rfl
@[simp] theorem runs_ask (x : Wish G) (k : x.Ans → Acts G α) :
    runs W g guard hid ideal i (.ask x k) s = runs W g guard hid ideal i (k (does W g guard hid ideal i x s).1) (does W g guard hid ideal i x s).2 := eval_bind ..
@[simp] theorem runs_wish (x : Wish G) : runs W g guard hid ideal i (wish x) s = does W g guard hid ideal i x s := runs_ask ..
@[simp] theorem runs_bind (p : Acts G α) (f : α → Acts G β) :
    runs W g guard hid ideal i (p >>= f) s = runs W g guard hid ideal i (f (runs W g guard hid ideal i p s).1) (runs W g guard hid ideal i p s).2 := by
  unfold runs; rw [show (p >>= f).serve _ s = _ from Law.serve_bind ..]; exact eval_bind ..
@[simp] theorem runs_map (f : α → β) (p : Acts G α) :
    runs W g guard hid ideal i (f <$> p) s = (f (runs W g guard hid ideal i p s).1, (runs W g guard hid ideal i p s).2) := runs_bind ..
variable {W g guard hid ideal i s}
theorem runs_fixed {p : Acts G α} (h : NoDraw p) : fixed g (p.serve (fun x s => s.wish W guard hid ideal i x) s) = .pure (runs W g guard hid ideal i p s) :=
  fixed_eval g (noDraw_serve h (fun x s => noDraw_wish W guard hid ideal i s x) s)
/-- Calls that keep the state. -/
theorem runs_mapM {f : α → Acts G β} {v : α → β} (l : List α) (h : ∀ a ∈ l, runs W g guard hid ideal i (f a) s = (v a, s)) :
    runs W g guard hid ideal i (l.mapM f) s = (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, runs_bind, h a (.head _), ih fun b m => h b (.tail _ m), runs_pure, List.map_cons]
theorem runs_each {n : ℕ} {f : Fin n → Acts G β} {v : Fin n → β} (h : ∀ a, runs W g guard hid ideal i (f a) s = (v a, s)) :
    runs W g guard hid ideal i (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    simp only [each, runs_bind, h 0, ih fun j => h j.succ, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) rfl
/-- Tags for k parties enter the list of tags made, the last one first. -/
theorem runs_tags {k : ℕ} (j : Fin k → Party G) (v : Dig) (e : Fin k → Tagged) :
    runs W g guard hid ideal i (each k fun n => (wish (.old κ (.tag (j n) v (e n))) : Acts G Mac)) s =
    (fun n => s.echoAt W g i κ (j n) true v (e n), { s with made := ((List.finRange k).map fun n => (κ (j n), i, j n, v, e n)).reverse ++ s.made }) := by
  induction k generalizing s with
  | zero => exact Prod.ext (funext fun j => j.elim0) rfl
  | succ n ih =>
    have : runs (α := Mac) W g guard hid ideal i (wish (.old κ (.tag (j 0) v (e 0)))) s =
        (s.echoAt W g i κ (j 0) true v (e 0), { s with made := (κ (j 0), i, j 0, v, e 0) :: s.made }) := (runs_wish ..).trans (eval_map ..)
    simp only [each, runs_bind, this, ih, runs_pure]
    exact Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) (by simp [List.finRange_succ])
variable (W g guard hid ideal i s)
@[simp] theorem does_ora (z) : does W g guard hid ideal i (.old κ (.ora z)) s = (g (.inr z), s) := rfl
@[simp] theorem does_hash (x) : does W g guard hid ideal i (.old κ (.hash x)) s =
    (g.cell (.base (.hash x.raw)), { s with seen := (.inl x, g.cell (.base (.hash x.raw))) :: s.seen }) := rfl
@[simp] theorem does_pub (x) : does W g guard hid ideal i (.old κ (.pub x)) s = (unspot i κ x (s.askAt W g hid ideal (spot i κ x)), s) := eval_map ..
@[simp] theorem does_nonce (u) : does W g guard hid ideal i (.old κ (.nonce u)) s = (g.cell (.nonce i u),
    { s with seen := (.inr (.inl (i, u)), g.cell (.nonce i u)) :: s.seen, vault := { s.vault with sources := (i, u) :: s.vault.sources } }) := rfl
theorem does_seeds (u th) : does W g guard hid ideal i (.old κ (.seeds u th)) s =
    if guard ∧ s.Crossed th false then (0, s) else (g.cell (.seeds i u th), s.note th false) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs <;> rfl
/-- The state after a run key of a batch is read. -/
def Mid.listed (j : Party G) (rid : Dig) : Mid G :=
  if j ∈ G.corrupt then s.note rid false else { s.note rid false with names := s.names ++ [((rid, pairOf i j), κ j)] }
theorem does_runKey (j rid) : does W g guard hid ideal i (.old κ (.runKey j rid)) s = if guard ∧ (s.Crossed rid false ∨ κ.new ≠ ∅) then (0, s) else
    let y := (s.listed i κ j rid).runAt W g hid i j (κ j) rid κ.new; (y, { s.listed i κ j rid with rks := (rid, y) :: s.rks }) := by
  simp only [does, Mid.wish, Mid.want]
  by_cases c : guard ∧ (s.Crossed rid false ∨ κ.new ≠ ∅)
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; exact (eval_map ..).trans (by unfold Mid.listed; split <;> rfl)
@[simp] theorem does_tag (j v e) : does W g guard hid ideal i (.old κ (.tag j v e)) s =
    (s.echoAt W g i κ j true v e, { s with made := (κ j, i, j, v, e) :: s.made }) := eval_map ..
theorem does_check (j v e y) : does W g guard hid ideal i (.old κ (.check j v e y)) s =
    (decide ((j ∈ G.corrupt ∨ (κ j, j, i, v, e) ∈ s.made) ∧ y = s.echoAt W g i κ j false v e), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · exact (eval_map ..).trans (by simp [c, Mid.echoAt])
  · simp [c]
theorem does_due (v S y) : does W g guard hid ideal i (.old κ (.due v S y)) s =
    (decide (¬ (guard ∧ s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ideal ∧ ¬ s.Out .view v S i κ) ∧
      y = total ((others S i).map fun j => s.markAt W g i κ .view j false v)), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · rw [decide_eq_false fun u => u.1 c]; rfl
  · exact (eval_map ..).trans (by rw [eval_mapM]; exact Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
theorem does_expects (v j y) : does W g guard hid ideal i (.old κ (.expects v j y)) s =
    (decide (¬ (guard ∧ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ideal ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)) ∧
      y = s.markAt W g i κ .view j false v), s) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs with c
  · exact Prod.ext (@decide_eq_false _ (_) fun u => u.1 c).symm rfl
  · exact (eval_map ..).trans (Prod.ext (decide_eq_decide.2 ⟨fun u => ⟨c, u⟩, fun u => u.2⟩) rfl)
@[simp] theorem does_cts (c) : does W g guard hid ideal i (.cts c) s =
    (g.cell (.base (.hash (.part c.bytes))), { s with seen := (.inr (.inr c), g.cell (.base (.hash (.part c.bytes)))) :: s.seen }) := rfl
theorem does_send (u t j) : does W g guard hid ideal i (.send u t j) s = (s.sends.lookup (i, u, t, j)).elim
    ((g.capsule W i s.ring.seeds u t j).1, { s with toChest := s.toChest.posted W g i u t j }) (·, s) := by
  refine (eval_map ..).trans ?_; rw [eval_send]; cases s.sends.lookup _ <;> rfl
/-- The identifier has served a batch, or a key run with other new parties. -/
def Mid.Barred (rid : Dig) (R : Finset (Party G)) : Prop := s.Crossed rid true ∨ ∃ y ∈ s.roles, y.1 = rid ∧ y.2 ≠ R
/-- The state after the name h is used in a key run. -/
def Mid.entered (j : Party G) (h : Option (Handle G)) (rid : Dig) (R : Finset (Party G)) : Mid G := { s.note rid true with toChest := (s.toChest.enter W i j h).cast rid R }
theorem does_flow (j h rid out R) : does W g guard hid ideal i (.flow j h rid out R) s = let x := if out then (i, j) else (j, i); let s' := s.entered W i j h rid R
    if guard ∧ s.Barred rid R then (0, { s with toChest := s.toChest.enter W i j h }) else if hid ∧ (j ∉ G.corrupt ∨ s'.toChest.Noted i j h rid) then
      let y := s'.toChest.judge i j h rid
      (if y.1 then g.extra (.flow rid x.1 x.2) else g.extra (.flow rid x.1 x.2) + g.extra (.off h rid x.1 x.2), { s' with toChest := y.2 })
    else let y := s'.runAt W g hid i j h rid R
      (update (s'.askAt W g hid ideal (.streams y (nums h R x.1 x.2))) .online (s'.padAt W g i j h rid x R), { s' with rks := (rid, y) :: s'.rks }) := by
  simp only [does, Mid.wish]
  by_cases c : guard ∧ s.Barred rid R
  · rw [if_pos c, if_pos (by exact c)]; rfl
  rw [if_neg c, if_neg (by exact c)]
  by_cases c' : hid ∧ (j ∉ G.corrupt ∨ (s.entered W i j h rid R).toChest.Noted i j h rid)
  · rw [if_pos c', if_pos (by exact c')]
    by_cases c'' : ((s.entered W i j h rid R).toChest.judge i j h rid).1
    · rw [if_pos c'', if_pos (by exact c'')]; rfl
    · rw [if_neg c'', if_neg (by exact c'')]; rfl
  · rw [if_neg c', if_neg (by exact c')]; exact (eval_bind ..).trans ((eval_bind ..).trans (eval_bind ..))
theorem does_wide (u th) : does W g guard hid ideal i (.wide u th) s = if guard ∧ s.Crossed th true then (0, s) else
    (wideOf (if hid then g.extra (.wide i u th) else g.extra (.base (.wide (g.extra (.base (.source (g.cell (.seeds i u th) 0))))))),
      { s.note th true with asked := (i, u, th) :: s.asked }) := by
  simp only [does, Mid.wish]; split_ifs <;> rfl
@[simp] theorem does_context (parts ρ ρ') : does W g guard hid ideal i (.context parts ρ ρ') s = (g.extra (.base (.context parts ρ ρ')), s) := rfl
/-- The state after party i seals on the hash v. -/
def Mid.closed (l : Label) (v : Dig) (S : Finset (Party G)) (m : Bytes) : Mid G := if s.Gave l v i then s else
  let new := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i)
  { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := new ++ s.fresh, held := (if ideal ∧ new ≠ [] then
    [((l, v, i), total ((others S i).map fun j => s.markAt W g i κ l j false v), shifted (g.cell (.cover l v i)) (List.replicate 48 0 ++ m))] else []) ++ s.held }
/-- The sealed message, on the state after the step. -/
def Mid.sealedAt (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Closed :=
  ((others S i).map fun j => s.markAt W g i κ l j true v,
    if last then (others S i).map fun j => if ideal ∧ (v, j, i) ∈ s.fresh then g.cell (.markHash v j i) else g.cell (.base (.markHash v (number κ.new j) (number κ.new i) (s.markAt W g i κ l j false v))) else [],
    under ((s.held.lookup (l, v, i)).elim (g.cell (.base (.cover l (total ((others S i).map fun j => s.markAt W g i κ l j false v)) v (number κ.new i)))) (·.2)) (List.replicate 48 0 ++ m))
theorem eval_close (l v S last m) : eval g (s.close W ideal i κ l v S last m) =
    ((s.closed W g ideal i κ l v S m).sealedAt W g ideal i κ l v S last m, s.closed W g ideal i κ l v S m) := by
  have pad (s : Mid G) (y) : eval g ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l y v (number κ.new i)))) (pure ·.2)) =
      (s.held.lookup (l, v, i)).elim (g.cell (.base (.cover l y v (number κ.new i)))) (·.2) := by cases s.held.lookup (l, v, i) <;> rfl
  have zip {γ} (f : Party G → Mark) (k : Party G × Mark → γ) : ((others S i).zip ((others S i).map f)).map k = (others S i).map fun j => k (j, f j) := by
    generalize others S i = o; induction o <;> simp_all
  have hash (s : Mid G) (y : Party G × Mark) : eval g (if ideal ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2))) =
      if ideal ∧ (v, y.1, i) ∈ s.fresh then g.cell (.markHash v y.1 i) else g.cell (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) := by split <;> rfl
  have tail (u : Mid G) (give : List Mark) : eval g (do
      let hashes ← if last then ((others S i).zip ((others S i).map fun j => u.markAt W g i κ l j false v)).mapM fun y =>
        if ideal ∧ (v, y.1, i) ∈ u.fresh then look (.markHash v y.1 i) else look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []
      let pad ← (u.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total ((others S i).map fun j => u.markAt W g i κ l j false v)) v (number κ.new i)))) (pure ·.2)
      pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), u) : Low G (Closed × Mid G)) = ((give, (u.sealedAt W g ideal i κ l v S last m).2), u) := by
    cases last
    · exact (eval_bind ..).trans <| (eval_bind ..).trans (congrArg (fun p => ((give, [], under p (List.replicate 48 0 ++ m)), u)) (pad u _))
    · refine (eval_bind ..).trans ((eval_bind ..).trans ?_)
      rw [pad, eval_mapM, zip]
      exact congrArg (fun p => ((give, p, _), u)) (List.map_congr_left fun j _ => hash u (j, _))
  unfold Mid.close
  rw [eval_bind, eval_mapM, eval_bind, eval_mapM]
  dsimp only
  by_cases c : s.Gave l v i
  · rw [if_pos c, show s.closed W g ideal i κ l v S m = s from if_pos c]; exact tail s _
  · rw [if_neg c, show s.closed W g ideal i κ l v S m = _ from if_neg c]
    dsimp only
    by_cases c' : ideal ∧ ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)).map (v, ·, i) ≠ []
    · rw [if_pos c', if_pos c', eval_bind, eval_map]; exact Eq.trans rfl (tail _ _)
    · rw [if_neg c', if_neg c']; exact Eq.trans rfl (tail _ _)
theorem does_close (l v S last m) : does W g guard hid ideal i (.old κ (.close l v S last m)) s = if guard ∧ ¬ s.Agrees l v S i κ then (([], [], []), s) else
    ((s.closed W g ideal i κ l v S m).sealedAt W g ideal i κ l v S last m, s.closed W g ideal i κ l v S m) := by
  simp only [does, Mid.wish, Mid.want]; split_ifs
  exacts [rfl, eval_close ..]
/-- The vault notes each draw. -/
def noting (k : Vault G) (i : Party G) : Wish G → Vault G | .old _ x => k.noted i x | _ => k
/-- A call changes the vault by the note of a draw alone, and keeps the seeds of the KEM and what falls have shown. -/
theorem does_vault (x : Wish G) : let s' := (does W g guard hid ideal i x s).2
    s'.vault = noting s.vault i x ∧ s'.ring.seeds = s.ring.seeds ∧ s'.ring.down = s.ring.down ∧ s'.ring.shown = s.ring.shown ∧ s'.opened = s.opened ∧
      s'.flows = s.flows ∧ s'.wides = s.wides ∧ s'.lates = s.lates ∧ s'.clashed = s.clashed := by
  cases x with
  | cts | context => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | flow j h rid out R =>
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h; obtain ⟨c, d, e'⟩ := ((s.toChest.enter W i j h).cast rid R).judge_eq i j h rid
    rw [does_flow]; dsimp only [Mid.entered]; rw [e', e]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | wide => rw [does_wide]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | old κ x =>
    have r : s.vault = s.vault ∧ s.ring.seeds = s.ring.seeds ∧ s.ring.down = s.ring.down ∧ s.ring.shown = s.ring.shown ∧ s.opened = s.opened ∧
      s.flows = s.flows ∧ s.wides = s.wides ∧ s.lates = s.lates ∧ s.clashed = s.clashed := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases x with
    | close => rw [does_close]; split; exacts [r, by unfold Mid.closed; split <;> exact r]
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact r
    | seeds => rw [does_seeds]; split <;> exact r
    | runKey => rw [does_runKey]; unfold Mid.listed; split_ifs <;> exact r
    | ora | hash => exact r
    | nonce => exact ⟨rfl, r.2⟩
end
theorem noDraw_mid (x : Svc G) : NoDraw (mid W guard hid ideal x s) := by
  cases x with
  | ora | side => exact fun _ => trivial
  | ask x => exact Hop.noDraw_map _ (@noDraw_ask G W hid ideal s (Bad.of s.vault.fallen.toFinset) x)
  | more x => exact Hop.noDraw_map _ (noDraw_more ..)
  | pk => trivial
  | fall j =>
    exact noDraw_ite trivial (Hop.noDraw_bind (noDraw_mapM noDraw_value _) fun _ => Hop.noDraw_bind (noDraw_mapM (fun _ => Hop.noDraw_map _ (noDraw_peek _)) _) fun _ =>
      Hop.noDraw_map _ (noDraw_fell _ _ _ (fun _ _ _ _ => trivial) fun _ _ => noDraw_peek _))
  | wish j x => exact noDraw_ite trivial (@noDraw_wish G W guard hid ideal j s (Bad.of s.vault.fallen.toFinset) x)
/-- The state after the fall of party j. -/
def Mid.fellAt (j : Party G) : Mid G :=
  let k := s.toChest.fellAt g hid j (fun rid k => (g.extra (.flow rid j k), g.extra (.flow rid k j))) fun u th => g.extra (.wide j u th)
  { s with
    toChest := k
    rks := (s.toChest.flowing j).map (fun x => (x.1, g.extra (.run x.2.2.1 x.1 (pairOf j x.2.1) (rising x.2.2.1 (s.toChest.role x.1) (pairOf j x.2.1))))) ++ s.rks
    clashed := s.clashed || ((s.named.filter (¬ ·.hidden)).map g.value).any fun y => k.route y ≠ s.toChest.route y }
/-- The answer to a fall. -/
theorem eval_fall (j) : eval g (mid W guard hid ideal (.fall j) s) = (s.toChest.store W j, if j ∈ s.vault.fallen then s else s.fellAt g hid j) := by
  rw [mid]; split
  · rfl
  · rw [eval_bind, eval_mapM, eval_bind, eval_mapM]; exact (eval_map ..).trans (by rw [eval_fell, funext (eval_value g)]; rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
