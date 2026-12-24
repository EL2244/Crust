import Refine.MoulinHelped.Join.Idle
import Refine.MoulinHelped.Join.LinkedCore
open Moulin.Proof.Box MoulinHelped
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}
abbrev Under (G : Setup) := GameState G × Safe G × KemState G

inductive Asks {Q : Type} {R : Q → Type} (A : Q → Prop) : Prog Q R α → Prop
  | ret {a} : Asks A (.ret a)
  | ask {q k} : A q → (∀ y, Asks A (k y)) → Asks A (.ask q k)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ y, Asks A (k y)) → Asks A (.draw p k)
section
variable {Q σ : Type} {R : Q → Type} {A : Q → Prop}
theorem Asks.keeps {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop} (h : ∀ q s f, A q → I s → I (ans q s f).2.1)
    {p : Prog Q R α} (hp : Asks A p) : ∀ s f, I s → I (runC ch ans p s f).2.1 := by
  induction hp with
  | ret => exact fun _ _ a => a
  | ask a _ ih => exact fun s f i => ih _ _ _ (h _ s f a i)
  | draw _ ih => exact fun s f i => ih _ _ _ i
theorem Asks.bind {p : Prog Q R α} (h : Asks A p) {g : α → Prog Q R β} (hg : ∀ a, Asks A (g a)) : Asks A (p >>= g) := by
  induction h with
  | ret => exact hg _
  | ask a _ ih => exact .ask a ih
  | draw _ ih => exact .draw ih
theorem Asks.map {p : Prog Q R α} (h : Asks A p) (g : α → β) : Asks A (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .ret
theorem Asks.seq {p : Prog Q R (α → β)} {q : Prog Q R α} (h : Asks A p) (hq : Asks A q) : Asks A (p <*> q) := by
  rw [seq_eq_bind_map]; exact h.bind fun _ => hq.map _
theorem asks_mapM {g : α → Prog Q R β} (h : ∀ a, Asks A (g a)) : ∀ l : List α, Asks A (l.mapM g)
  | [] => .ret
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (asks_mapM h l).bind fun _ => .ret
end

def LateStep : Vault G → Prop | .step l .. => ∃ e, l.runBelow = .inr e | _ => False
def Below (late : Prop) : StepCall G ⊕ SecretCall G → Prop | .inl x => Made x ∧ (x matches .next .. | .fastNext .. → late) | .inr _ => True
theorem asks_pads {A : StepCall G ⊕ SecretCall G → Prop} (h : ∀ a b c, A (.inr (.onlinePad a b c))) (l : Link G) : Asks A (l.pads false) :=
  (asks_mapM (fun _ => ((Asks.ask (h ..) fun _ => .ret).map _).seq (.ask (h ..) fun _ => .ret)) _).map _
theorem asks_repad {A : StepCall G ⊕ SecretCall G → Prop} (h : ∀ a b c, A (.inr (.onlinePad a b c))) (l : Link G) : Asks A (l.repad false) :=
  have one (y j) : Asks A (l.signed y j) := ((Asks.ask (h ..) fun _ => .ret).map _).seq (.ask (h ..) fun _ => .ret)
  (asks_mapM (fun _ => (one ..).bind fun _ => Asks.map (by split; exacts [one .., .ret]) _) _).map _
theorem vault_asks (v : Vault G) : Asks (Below (LateStep v)) (v.answer false) := by
  have sec (x : SecretCall G) : Asks (Below (LateStep v)) (safely x) := .ask trivial fun _ => .ret
  have arc (l : Link G) (o i j) : Asks (Below (LateStep v)) (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;> first | exact sec _ | exact .ret
  cases v
  case step l r p =>
    simp only [Vault.answer]
    rcases e : l.runBelow with e' | e'
    · refine (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _).bind fun _ => ?_
      split_ifs <;> refine Asks.bind (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
        Asks.bind (by first | exact .ret | exact sec _) fun _ => Asks.ask (by exact ⟨trivial, nofun⟩) fun _ => .ret
    · simp only [Sum.elim]
      split
      exacts [(asks_pads (fun _ _ _ => trivial) l).bind fun _ => .ask ⟨trivial, fun _ => ⟨_, e⟩⟩ fun _ => .ret, .ask ⟨trivial, fun _ => ⟨_, e⟩⟩ fun _ => .ret]
  case abort l =>
    simp only [Vault.answer]
    split
    · refine Asks.bind (.ask ⟨trivial, nofun⟩ fun _ => .ret) fun y => ?_
      split
      exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
    · exact .ret
  case audit l b => exact (asks_mapM (fun _ => by apply sec) _).map _
  case sec => exact sec _
  case owed l => exact asks_repad (fun _ _ _ => trivial) l
  case fastSign l _ _ _ => exact (asks_pads (fun _ _ _ => trivial) l).bind fun _ => .ask ⟨trivial, nofun⟩ fun _ => .ret
  all_goals first | exact .ask ⟨trivial, nofun⟩ fun _ => .ret | exact Asks.map (.ask ⟨trivial, nofun⟩ fun _ => .ret) _
theorem vault_step (v : Vault G) (b : Under G) (f : Feed) :
    (Bare' b.1.1 → Bare' (vaultAt k X ch v b f).2.1.1.1) ∧ More (LateStep v) b.1.2 (vaultAt k X ch v b f).2.1.1.2 := by
  refine (vault_asks v).keeps (I := fun b' : Under G => (Bare' b.1.1 → Bare' b'.1.1) ∧ More (LateStep v) b.1.2 b'.1.2) ?_ b f
    ⟨id, .same rfl⟩
  rintro (x | x) s f a ⟨i, m⟩
  · obtain ⟨u, n, e, w⟩ := (core_all x a.1 s.1).run ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f
    exact ⟨u ∘ i, m.trans ⟨n, e, fun c => w fun y => c (a.2 y)⟩⟩
  · exact ⟨i, m⟩

theorem vault_waited (v : Vault G) (b : Under G) (f : Feed) (h : Waited b.1.2) : Waited (vaultAt k X ch v b f).2.1.1.2 := by
  refine (vault_asks v).keeps (I := fun b' : Under G => Waited b'.1.2) ?_ b f h
  rintro (x | x) s f a i
  exacts [(core_waited x a.1 s.1 i).run ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f, i]
theorem wire_waited (x : ByteMove G) (w : Wires G) (b : Under G) (f : Feed) (h : Waited b.1.2) : Waited (wireAt k X ch x w b f).2.1.2.1.2 :=
  runC_keeps ch (I := fun b : Under G => Waited b.1.2) (fun v s f => vault_waited v s f) _ b f h
theorem wire_bare (x : ByteMove G) (w : Wires G) (b : Under G) (f : Feed) (h : Bare' b.1.1) : Bare' (wireAt k X ch x w b f).2.1.2.1.1 :=
  runC_keeps ch (I := fun b : Under G => Bare' b.1.1) (fun v s f => (vault_step v s f).1) _ b f h
theorem wire_more (x : ByteMove G) (w : Wires G) (b : Under G) (f : Feed) : More True b.1.2 (wireAt k X ch x w b f).2.1.2.1.2 :=
  runC_keeps ch (I := fun b' : Under G => More True b.1.2 b'.1.2) (fun v s f i => i.trans
    (let ⟨n, e, _⟩ := (vault_step (k := k) (X := X) (ch := ch) v s f).2; ⟨n, e, fun u => absurd trivial u⟩)) _ b f (.same rfl)
variable (k X ch) in
def Leaves (x : W G α) (V : α → Prop) : Prop :=
  ∀ w b f, (runW k X ch x w b f).2.1.1.2.stored = b.1.2.stored ∧ ∀ a, (runW k X ch x w b f).1.1 = some a → V a
abbrev Lets (k : Kit G) (X : Tables) (ch : Pick) (x : W G α) : Prop := Leaves k X ch x fun _ => True
theorem lv_pure {V : α → Prop} {a : α} (h : V a) : Leaves k X ch (pure a) V := fun _ _ _ => ⟨rfl, fun _ e => Option.some.inj e ▸ h⟩
theorem lv_fail {V : α → Prop} : Leaves k X ch failure V := fun _ _ _ => ⟨rfl, nofun⟩
theorem lv_bind {x : W G α} {g : α → W G β} {V V'} (hx : Leaves k X ch x V) (hg : ∀ a, V a → Leaves k X ch (g a) V') :
    Leaves k X ch (x >>= g) V' := by
  intro w b f
  have := hx w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [⟨this.1, nofun⟩, (hg a (this.2 a rfl) w' b' f').imp_left (·.trans this.1)]
theorem lt_bind {x : W G α} {g : α → W G β} {V'} (hx : Lets k X ch x) (hg : ∀ a, Leaves k X ch (g a) V') :
    Leaves k X ch (x >>= g) V' := lv_bind hx fun a _ => hg a
theorem lt_down (v : Vault G) (h : ¬ LateStep v := by nofun) : Lets k X ch (MoulinHelped.down v) := fun _ b f =>
  ⟨let ⟨_, e, u⟩ := (vault_step (k := k) (X := X) (ch := ch) v b f).2; e.trans (by rw [u h]; rfl), fun _ _ => trivial⟩
theorem lt_hash (s p) : Lets k X ch (Hash s p) := lt_down _
theorem lt_need (p : Prop) : Lets k X ch (need' p) := by
  unfold need'; split
  exacts [lv_pure trivial, lv_fail]
theorem lt_map {x : W G α} (g : α → β) (hx : Lets k X ch x) : Lets k X ch (g <$> x) := by
  rw [map_eq_pure_bind]; exact lt_bind hx fun _ => lv_pure trivial
theorem lt_modify {g : Wires G → Wires G} : Lets k X ch (modify g : W G PUnit) := fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩
theorem lt_get : Lets k X ch (get : W G (Wires G)) := fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩
theorem lt_set (w : Wires G) : Lets k X ch (set w : W G PUnit) := fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩
theorem lt_mapM {l : List α} {g : α → W G β} (hg : ∀ x, Lets k X ch (g x)) : Lets k X ch (l.mapM g) := by
  induction l with
  | nil => exact lv_pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact lt_bind (hg a) fun _ => lt_bind ih fun _ => lv_pure trivial
theorem lt_filterM {l : List α} {g : α → W G Bool} (hg : ∀ x, Lets k X ch (g x)) : Lets k X ch (l.filterM g) := by
  have aux : ∀ (l accept : List α), Lets k X ch (List.filterAuxM g l accept) := by
    intro l
    induction l with
    | nil => exact fun _ => lv_pure trivial
    | cons a l ih => exact fun _ => lt_bind (hg a) fun _ => ih _
  exact lt_bind (aux _ _) fun _ => lv_pure trivial
theorem lt_entry (l : Link G) (b : Message G) (f : MoulinHelped.Field G) : Lets k X ch (l.entry b f) := by
  cases f <;> try exact lv_pure trivial
  simp only [Link.entry]
  split
  exacts [lt_map _ (lt_mapM fun _ => lt_down _), lt_map _ (lt_mapM fun _ => lt_down _), lt_down _]
theorem lt_message (l : Link G) (b : Message G) : Lets k X ch (l.message b) := by
  refine lt_map _ (lt_mapM fun f => lt_bind (lt_entry l b f) fun x => ?_)
  split
  exacts [lt_map _ (lt_mapM fun _ => lt_down _), lt_map _ (lt_mapM fun _ => lt_down _), lv_pure trivial]
theorem lt_spoiled (l : Link G) (x : Cut G) : Lets k X ch (l.spoiled x) := by
  refine lt_map _ (lt_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [lt_map _ (lt_down _), lt_map _ (lt_down _), lv_pure trivial]
theorem lt_facts (l : Link G) (x s common) : Lets k X ch (l.facts x s common) := fun w b f => by
  obtain ⟨_, e⟩ := facts_run k X ch w b f l x s common
  rw [e]; exact ⟨rfl, fun _ _ => trivial⟩
theorem lv_keyed (l : Link G) (x : Cut G) (s : Wires G) : Leaves k X ch (l.keyed k x s) fun l' => l'.runBelow = l.runBelow := by
  unfold Link.keyed
  dsimp only
  split <;> refine lt_bind (by first | exact lv_pure trivial | exact lt_hash _ _) fun y =>
    lt_bind (lt_mapM fun ⟨⟨_, _⟩, _⟩ => lt_bind (lt_need _) fun _ => lt_map _ (lt_down _)) fun _ =>
      lt_bind (lt_mapM fun _ => lt_map _ (lt_down _)) fun _ => lv_pure rfl
theorem lt_put (l : Link G) (c : ℕ) (said : Response G) : Lets k X ch (l.put c said) := by
  cases said
  case sent b => exact lt_bind lt_modify fun _ => lt_message _ _
  all_goals exact lt_bind lt_modify fun _ => lv_pure trivial
theorem lt_keyHash (key : KeyInfo) : Lets k X ch (keyHash key : W G Bytes) :=
  lt_bind (lt_down _) fun _ => lt_bind (lt_hash _ _) fun _ => lt_hash _ _
end Refine.Helped.Cored
