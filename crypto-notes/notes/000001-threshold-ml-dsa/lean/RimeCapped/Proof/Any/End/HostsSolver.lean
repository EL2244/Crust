import RimeCapped.Proof.Any.End.HostsDue
import RimeCapped.Proof.End.Swap
/-! # Any T of N: the simulator makes at most two calls of H of its own for each attempt -/
noncomputable section
namespace RimeCapped.Any.Count
open Classical Finset Function Common RimeCapped.Count
variable {G : Sharing} {α β : Type} {early : Bool} {S : Source G} {A : Mat}

variable (early S A) in
/-- With n calls left, the player ends with a value, a state of the box and a number of calls left that meet P. -/
def Pays (p : Box.Player G α) (b : Box.State S) (n : ℕ) (P : α → Box.State S → ℕ → Prop) : Prop :=
  Law.Spends (fun _ => true) (p.serve (passOn (Box.answer early S A)) b) n fun r left => P r.1 r.2 left
theorem Pays.mono {p : Box.Player G α} {b n n'} {P P' : α → Box.State S → ℕ → Prop} (h : Pays early S A p b n P) (l : n ≤ n')
    (i : ∀ a b m m', m ≤ m' → P a b m → P' a b m') : Pays early S A p b n' P' :=
  spends_mono h l fun r => i r.1 r.2
theorem pays_hash {y : Bytes} {f : Out → Box.Player G α} {b n P} (h : ∀ o, Pays early S A (f o) b n P) :
    Pays early S A (Sim.hash y >>= f) b (n + 1) P := ⟨Nat.le_add_left _ _, h⟩
theorem pays_box {c : Box.Call G} {f : c.Reply → Box.Player G α} {b n P}
    (h : ∀ r ∈ (Box.answer early S A c b).support, Pays early S A (f r.1) r.2 n P) : Pays early S A (Sim.box c >>= f) b n P := h
theorem pays_elim (o : Option β) {x : Box.Player G α} {f : β → Box.Player G α} {b n P} (hx : Pays early S A x b n P)
    (hf : ∀ a, Pays early S A (f a) b n P) : Pays early S A (o.elim x f) b n P := by
  cases o
  exacts [hx, hf _]
theorem pays_of_calls {p : Box.Player G α} {k m : ℕ} {X : α → Prop} (h : p.Calls Sum.isLeft k) (hX : Leaves X p) (b : Box.State S) :
    Pays early S A p b (k + m) fun a b' left => X a ∧ (∀ i, att b i ≤ att b' i) ∧ m ≤ left := by
  induction p generalizing k b with
  | ret a => exact ⟨hX, fun _ => le_rfl, Nat.le_add_left _ _⟩
  | draw q f ih => exact fun x _ => ih x (h x) (hX x) b
  | ask x f ih =>
    cases x with
    | inl y =>
      have h1 : 1 ≤ k := h.1
      exact (pays_hash (y := y) fun o => ih o (h.2 o) (hX o) b).mono (by simp only [Sum.isLeft_inl, Bool.toNat_true]; omega)
        fun _ _ _ _ l e => ⟨e.1, e.2.1, e.2.2.trans l⟩
    | inr c =>
      exact pays_box (c := c) fun r hr => (ih r.1 (h.2 r.1) (hX r.1) r.2).mono le_rfl
        fun _ _ _ _ l e => ⟨e.1, fun i => (att_le c b hr i).trans (e.2.1 i), e.2.2.trans l⟩
theorem read_calls (s : Sim.State G) (y : Bytes) : (Sim.read s y).Calls Sum.isLeft 1 := by
  unfold Sim.read
  cases s.written y
  exacts [.call_one _, .pure _ _]
theorem box_calls (c : Box.Call G) : (Sim.box c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem calls_elim {Q : Type} {R : Q → Type} {o : Q → Bool} {k : ℕ} (v : Option β) {x : Prog Q R α} {f : β → Prog Q R α}
    (hx : x.Calls o k) (hf : ∀ a, (f a).Calls o k) : (v.elim x f).Calls o k := by
  cases v
  exacts [hx, hf _]

/-- Two calls are left for each attempt that may still cost them, and m more. -/
def Left (m : ℕ) (r : β × Sim.State G) (b : Box.State S) (left : ℕ) : Prop := Named r.2 (att b) ∧ 2 * due r.2 (att b) + m ≤ left
theorem Left.mono {m : ℕ} (r : β × Sim.State G) (b : Box.State S) (n n' : ℕ) (l : n ≤ n') (h : Left m r b n) : Left m r b n' :=
  ⟨h.1, h.2.trans l⟩
variable {s : Sim.State G} {b : Box.State S} {m : ℕ}
theorem pays_calm {p : Box.Player G (β × Sim.State G)} {k : ℕ} (hs : Named s (att b)) (h : p.Calls Sum.isLeft k)
    (hX : Leaves (fun r => Calm s r.2) p) : Pays early S A p b (k + (2 * due s (att b) + m)) (Left m) :=
  (pays_of_calls h hX b).mono le_rfl fun _ _ _ _ l e => ⟨e.1.named e.2.1 hs, by have := due_le (e.1.due e.2.1); omega⟩

variable (shown : Key G) (img : Vec 6 Fq → Vec 6 Fq) (hs : Named s (att b))
include hs
theorem pays_draw (i ℓ join) : Pays early S A (Sim.answer A shown img (.draw i ℓ join) s) b (2 * due s (att b) + m) (Left m) := by
  rw [Sim.answer]
  refine pays_elim _ ⟨hs, le_rfl⟩ fun key => ?_
  · refine pays_box fun r hr => ?_
    rw [mem_pure hr]
    dsimp only
    split
    · exact ⟨hs, le_rfl⟩
    rename_i h
    obtain ⟨h0, h⟩ := not_or.1 h
    obtain ⟨⟨h1, -⟩, h2⟩ := not_not.1 h
    have d : Due s (att b) (i, att b i) := .inl ⟨h0, le_rfl⟩
    have last (keys : G.ρ.Keys) (τ : Sim.Toss G) (arm) (n : ℕ) (hτ : τ.o.isSome → join.isSome)
        (hn : 2 * due s (att b) + m ≤ n + if τ.o.isSome then 2 else 0) :
        Pays early S A (Sim.box (.draw i ℓ arm) >>= fun k => pure (k.join.elim (some (0, keys), { s with lost := true }) fun k =>
          (some (Row.low k, keys), { s with log := s.log.drawn (i, (b.books i).att) ℓ join (Row.low k) keys k τ }))) b n (Left m) := by
      refine pays_box fun r hr => ?_
      obtain ⟨l, up⟩ := draw_att hr
      have lt {s' : Sim.State G} (sub : ∀ n, Due s' (att r.2) n → Due s (att b) n)
          (out : τ.o.isSome → ¬ Due s' (att r.2) (i, att b i)) : 2 * due s' (att r.2) + m ≤ n := by
        split_ifs at hn with e
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hτ e)
          have := due_lt sub (n := (i, att b i)) (mem_sdiff.1 (h2 x hx).1).2 h1 d (out e)
          omega
        · have := due_le sub
          omega
      show Left m _ _ _
      rcases e : r.1.join with _ | k
      · have c : Calm s { s with lost := true } := ⟨rfl, fun _ => rfl⟩
        refine ⟨c.named l hs, lt (c.due l) fun _ => ?_⟩
        rintro (f | ⟨t, f, -⟩)
        · exact f.1 rfl
        · exact (hs _ (Option.isSome_of_mem f)).2.1.false
      · have up := up (by cases e' : r.1 <;> simp_all)
        cases join with
        | none =>
          have c : Calm s { s with log := s.log.drawn (i, (b.books i).att) ℓ none (Row.low k) keys k τ } := ⟨rfl, id⟩
          exact ⟨c.named l hs, lt (c.due l) fun e => nomatch hτ e⟩
        | some x =>
          have c : Sets (i, att b i) ⟨x.S, x.num, Row.low k + x.base, keys, none, τ⟩ s
            { s with log := s.log.drawn (i, (b.books i).att) ℓ (some x) (Row.low k) keys k τ } := ⟨rfl, id⟩
          exact ⟨c.named l hs ⟨(mem_sdiff.1 (h2 x rfl).1).2, up, h1⟩,
            lt (c.due l fun _ _ => d) fun e => c.not_due up fun f => by simp [show τ.o = none from f.2] at e⟩
    intro keys _ coins _
    show Pays early S A (ite _ _ _) b _ _
    split
    · rename_i e
      obtain ⟨x, hx, -⟩ := e
      have := due_lt (s := s) (s' := { s with lost := true }) (a' := att b) (Calm.due ⟨rfl, fun _ => rfl⟩ fun _ => le_rfl) (n := (i, att b i))
        (mem_sdiff.1 (h2 x hx).1).2 h1 d (by
          rintro (f | ⟨t, f, -⟩)
          · exact f.1 rfl
          · exact (hs _ (Option.isSome_of_mem f)).2.1.false)
      intro o _
      exact (pays_hash fun v => last keys ⟨coins, some o, sampleInBall v⟩ _ (2 * due s (att b) + m - 1)
        (fun _ => Option.isSome_of_mem hx) (by simp only [Option.isSome_some, if_true]; omega)).mono (by omega) Left.mono
    · exact last keys ⟨coins, none, 0⟩ _ _ nofun (Nat.le_add_right _ _)
theorem pays_reveal (n aim) : Pays early S A (Sim.answer A shown img (.reveal n aim) s) b (2 * due s (att b) + m) (Left m) := by
  have calm {r : Option (G.ρ.Index × Option G.ρ.Fine) × Sim.State G} (c : Calm s r.2) :
      Pays early S A (pure r) b (2 * due s (att b) + m) (Left m) := by
    simpa using pays_calm (early := early) (A := A) (m := m) (k := 0) (p := pure r) hs (.pure _ _) c
  rw [Sim.answer]
  cases (s.log.attempts n).filter (·.stage ∈ [.drawn, .dropped, .kept]) with
  | none => exact calm ⟨rfl, id⟩
  | some u =>
    rw [Option.elim_some]
    cases u.kept with
    | none => exact calm ⟨rfl, id⟩
    | some v =>
      rw [Option.elim_some]
      rcases e : s.log.aims n u aim with _ | ⟨j, t, x, e'⟩
      · exact calm ⟨rfl, id⟩
      have ht : s.log.teams j = some t ∧ t.aim = none := by
        simp only [Core.Record.aims, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨j, -, t, ht, x, -, k, -, e', -, h, rfl, rfl, -⟩ := e
        exact ⟨ht, h.2.1⟩
      have hj := hs j (by rw [ht.1]; rfl)
      let X (r : Option (G.ρ.Index × Option G.ρ.Fine) × Sim.State G) : Prop := ∃ t', t'.aim ≠ none ∧ Sets j t' s r.2
      have fin {k : ℕ} {p} (hk : k ≤ if t.val.o = none then 2 else 0) (h : Prog.Calls Sum.isLeft p k) (hX : Leaves X p) :
          Pays early S A p b (2 * due s (att b) + m) (Left m) := by
        have lt {s' a' t'} (l : ∀ i, att b i ≤ a' i) (h : t'.aim ≠ none) (c : Sets j t' s s') : 2 * due s' a' + k ≤ 2 * due s (att b) := by
          have sub := c.due l fun e => (h e).elim
          split_ifs at hk with e
          · have := due_lt sub hj.1 hj.2.2 (.inr ⟨t, ht.1, ht.2, e⟩) (c.not_due (hj.2.1.trans_le (l _)) fun f => h f.1)
            omega
          · have := due_le sub
            omega
        have := lt (s' := { s with log := { s.log with teams := update s.log.teams j (some { t with aim := some (v.I, []) }) } })
          (fun _ => le_rfl) (by exact Option.some_ne_none _) ⟨rfl, id⟩
        refine (pays_of_calls (m := 2 * due s (att b) + m - k) h hX b).mono (by omega) fun r b' _ _ l e => ?_
        obtain ⟨⟨t', h, c⟩, l', e⟩ := e
        have := lt l' h c
        exact ⟨c.named l' hs ⟨hj.1, hj.2.1.trans_le (l' _), hj.2.2⟩, by omega⟩
      simp only [Option.elim_some]
      cases eo : t.val.o with
      | none =>
        refine fin (k := 1 + (1 + 0)) (by simp [eo]) ?_ ?_
        · simp only [Option.isSome_none, Bool.false_eq_true, if_false, bind_assoc]
          exact (read_calls _ _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => trivial
        · simp only [Option.isSome_none, Bool.false_eq_true, if_false, bind_assoc]
          exact leaves_any _ fun _ => leaves_any _ fun _ => ⟨_, by exact Option.some_ne_none _, rfl, fun l => by simp [l]⟩
      | some o => exact fin (k := 0) (Nat.zero_le _) trivial ⟨_, by exact Option.some_ne_none _, rfl, fun l => by simp [l]⟩
theorem pays_answer (c : Core.Call G) :
    Pays early S A (Sim.answer A shown img c s) b (c.isHash.toNat + (2 * due s (att b) + m)) (Left m) := by
  have calm : Calm s s := ⟨rfl, id⟩
  cases c with
  | draw i ℓ join => exact (pays_draw shown img hs i ℓ join).mono (Nat.le_add_left _ _) Left.mono
  | reveal n aim => exact (pays_reveal shown img hs n aim).mono (Nat.le_add_left _ _) Left.mono
  | hash y => exact pays_calm hs (read_calls s y).map (leaves_map _ fun _ => calm)
  | books | slot | close => exact pays_calm hs (box_calls _).map (leaves_map _ fun _ => calm)
  | deal rest =>
    refine pays_calm hs (.pure _ _) ?_
    show Calm s (ite _ _ _ : _ × _).2
    split <;> exact calm
  | flag n =>
    refine pays_calm hs (.pure _ _) ?_
    show Calm s (Option.elim _ _ _ : _ × _).2
    cases s.log.member n .shown <;> exact calm
  | refine n how =>
    rw [Sim.answer]
    refine pays_calm hs (calls_elim _ (.pure _ _) fun u => calls_elim _ (.pure _ _) fun x => ?_)
      (leaves_elim _ calm fun u => leaves_elim _ calm fun x => leaves_any _ fun _ => calm)
    exact (calls_elim (k := 0) _ (.pure _ _) fun _ => (box_calls _).map).bind (b := 0) fun _ => trivial
  | respond n =>
    rw [Sim.answer]
    refine pays_calm hs (calls_elim _ (.pure _ _) fun u => (box_calls _).bind (b := 0) fun _ => trivial)
      (leaves_elim _ calm fun u => leaves_any _ fun z => ?_)
    show Calm s (ite _ _ _)
    split <;> exact calm
omit hs
theorem pays_serve {B : Prog (Core.Call G) Core.Call.Reply α} {n : ℕ} (h : Law.Calls Core.Call.isHash B n) (hs : Named s (att b)) :
    Pays early S A (B.serve (Sim.answer A shown img) s) b (n + (2 * due s (att b) + m)) fun _ _ left => m ≤ left := by
  induction B generalizing n s b with
  | ret a => show m ≤ _; omega
  | draw q f ih => exact fun x hx => ih x (h x hx) hs
  | ask c f ih =>
    have h1 := h.1
    show Law.Spends _ ((Sim.answer A shown img c s >>= _).serve _ b) _ _
    rw [serve_seq]
    refine spends_bind (spends_mono (pays_answer (m := n - c.isHash.toNat + m) shown img hs c) (by omega) fun r _ _ l l' => ?_)
    have := l'.2
    exact (ih r.1.1 (h.2 _) l'.1).mono (by omega) fun _ _ _ _ l e => e.trans l
/-- A run of the caller beside the simulator, and then a part with at most m calls of H. -/
theorem run_calls (h1 : 1 ≤ G.ρ.T) (h2 : G.ρ.T < G.N) {B : Core.Player G} {n : ℕ} (h : Law.Calls Core.Call.isHash B n)
    {f : Forgery × Sim.State G → Box.Player G α} (hf : ∀ r, (f r).Calls Sum.isLeft m) :
    Law.Calls (fun _ => true) (Box.run early S A (Sim.serve A shown img B >>= f)) (n + 2 * holders G * G.ρ.Qa + m) := by
  rw [Box.run, Count.beside_eq, serve_seq]
  refine calls_map (calls_after (m := m) (spends_mono (pays_serve (m := m) shown img h nofun) ?_ fun _ _ _ l l' => l'.trans l) fun r => ?_)
  · have := due_start (s := ⟨none, .empty, fun _ => none, [], false⟩)
      (a := att (S := S) ⟨fun _ => .empty, fun _ => none, fun _ => none, S.start⟩) h1 h2
    rw [mul_assoc]; omega
  have := Prog.Calls.serve (o := Sum.isLeft) (o' := fun _ => true) (k := 1) (h := passOn (Box.answer early S A))
    (fun x s => by cases x; exacts [(Prog.Calls.call_one _).map, .sample _ _]) (hf r.1) r.2
  rw [one_mul] at this
  exact this.law
end RimeCapped.Any.Count
