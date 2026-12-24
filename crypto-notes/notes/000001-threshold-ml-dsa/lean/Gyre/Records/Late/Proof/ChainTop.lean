import Gyre.Records.Late.Proof.ChainDeal
import Gyre.Records.Late.Proof.ChainFixed
import Gyre.Records.Late.Proof.ChainCount
import Gyre.Engine.Proof.Luck
import Gyre.Engine.Proof.GyreGood
/-! # The chance of luck, from the rule on hash chains -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Late.Chain (val walk note carry Code lazy_ro)
open scoped ENNReal
variable {p : Setup} {κ : Kinds p} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) {α β : Type}

def spot : In κ → Point κ ⊕ Far κ
  | .hash n => .inl (.inl n) | .kappa k sid i l => .inl (.inr (.inl (k, sid, i, l))) | .challenge a => .inl (.inr (.inr a))
  | .stream k sid i l => .inr (.inl (k, sid, i, l)) | .pad k sid d u i l => .inr (.inr (k, sid, d, u, i, l))
def part' : (y : In κ) → Two (fun _ => Val κ) Far.Out (spot y) → y.Out
  | .hash _ | .kappa .. => Prod.fst | .challenge _ => Prod.snd | .stream .. | .pad .. => id
theorem spot_inj : Function.Injective (spot (κ := κ)) := by
  intro a b h; cases a <;> cases b <;> simp_all [spot]
theorem spot_law (y : In κ) : (Late.Chain.laws (spot y)).map (part' y) = y.law := by
  cases y
  exacts [unif_fst, unif_fst, unif_snd, PMF.map_id _, PMF.map_id _]
variable (γ : Point κ → Val κ) (g : (z : Far κ) → z.Out)
def tab (y : In κ) : y.Out := part' y (val γ g (spot y))
abbrev trail := walk spot part' γ g
theorem trail_leaves (b : Bool) {P : α → Prop} {f : (y : Empty ⊕ In κ) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) In.Out y)}
    (hf : ∀ y, f (.inr y) = pure (tab γ g y)) (c : Code In.Out α) (h : Leaves P (c.via f)) (D) : ∀ r ∈ (lawWith (trail γ g b) c D).support, P r.1 := by
  induction c generalizing D with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih =>
    intro r hr
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih a (h a) D r hr
  | ask y k ih =>
    rcases y with a | y
    · exact a.elim
    · rw [Prog.ask_eq, via_bind, via_call, hf] at h
      rw [Prog.ask_eq, lawWith_call_seq, trail, walk, PMF.pure_bind]
      exact ih _ h _
theorem mem_note {X Y Z : Type} (γ : X → Y) (D : Finset (X × Y)) (x : X) : (x, γ x) ∈ note (Z := Z) γ D (.inl x) := by
  unfold note; convert mem_insert_self _ D
theorem trail_grows (b : Bool) (c : Code In.Out α) (D) : ∀ r ∈ (lawWith (trail γ g b) c D).support, D ⊆ r.2 :=
  lawWith_inv (Inv := (D ⊆ ·)) (by
    rintro (a | y) D' h r hr
    · exact a.elim
    · rw [(PMF.mem_support_pure_iff ..).1 hr]
      refine h.trans ?_
      cases b
      · show D' ⊆ note γ D' (spot y)
        cases spot y
        exacts [by unfold note; convert subset_insert _ D', Subset.refl _]
      · exact Subset.refl _) c (Subset.refl _)
variable {F γ g} in
theorem Backed.mono {D D'} (h : D ⊆ D') {e} (b : Backed F γ g D e) : Backed F γ g D' e := by
  rcases e with _ | ⟨x, y⟩
  · exact ⟨b.1, fun n hn => h (b.2 n hn)⟩
  · cases x
    exacts [b, ⟨b.1, h b.2⟩, ⟨b.1, h b.2⟩, b, b]
theorem trail_code (c : Prog κ.Node (fun _ => κ.Digest) κ.Digest) (h : NoDraw c) (D) :
    ∀ r ∈ (lawWith (trail γ g false) (c.via fun x => Late.below (.hash x)) D).support, r.1 = value (fun n => (γ (.inl n)).1) c ∧
      ∀ n ∈ reads (fun n => (γ (.inl n)).1) c, (.inl n, γ (.inl n)) ∈ r.2 := by
  induction c generalizing D with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, by simp [reads]⟩
  | draw => exact h.elim
  | ask x k ih =>
    rw [Prog.ask_eq, via_bind, via_call, Late.below, lawWith_call_seq, trail, walk, PMF.pure_bind]
    intro r hr
    obtain ⟨a, b⟩ := ih _ (h _) _ r hr
    exact ⟨a, List.forall_mem_cons.2 ⟨trail_grows γ g false _ _ r hr (mem_note (Z := Far κ) γ D _), b⟩⟩
theorem trail_resolve (hF : ∀ a, NoDraw (F.code a)) (c : Act κ Empty (fun _ => Unit) α) (l D) (h : ∀ e ∈ l, Backed F γ g D e) :
    ∀ r ∈ (lawWith (trail γ g false) (c.serve (resolve F) l) D).support, ∀ e ∈ r.1.2, Backed F γ g r.2 e := by
  refine lawWith_serve_inv (Inv := fun l D => ∀ e ∈ l, Backed F γ g D e) ?_ c h
  rintro (a | a | y) l D h r hr
  · exact a.elim
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    exact List.forall_mem_cons.2 ⟨trail_code γ g _ (hF a) D x hx, fun e he => (h e he).mono (trail_grows γ g _ _ _ x hx)⟩
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    have up e he := (h e he).mono (trail_grows γ g _ _ _ x hx)
    rw [Late.below, lawWith_call] at hx
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    cases y
    · exact List.forall_mem_cons.2 ⟨rfl, up⟩
    · exact List.forall_mem_cons.2 ⟨⟨rfl, mem_note (Z := Far κ) γ D _⟩, up⟩
    · exact List.forall_mem_cons.2 ⟨⟨rfl, mem_note (Z := Far κ) γ D _⟩, up⟩
    · exact List.forall_mem_cons.2 ⟨rfl, up⟩
    · exact up
theorem trail_answer (hF : ∀ a, NoDraw (F.code a)) (ω : Draws κ) (x s D) (h : ∀ e ∈ s.1.log, Backed F γ g D e) :
    ∀ r ∈ (lawWith (trail γ g (oracles x)) (answer F Γ H E plainHook ω x s) D).support, ∀ e ∈ r.1.2.1.log, Backed F γ g r.2 e := by
  intro r hr
  rcases x with x | mv
  · have : r.1.2 = s := by
      refine lawWith_leaves (P := fun y => y.2 = s) ?_ _ r hr
      cases x <;> try exact fun _ => rfl
      rename_i k _ _ _ _ _
      cases k
      · simp only [answer]; split
        exacts [fun _ => rfl, rfl]
      · exact fun _ => rfl
    rw [this]; exact fun e he => (h e he).mono (trail_grows γ g _ _ _ r hr)
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    exact trail_resolve F γ g hF _ _ _ h x hx
theorem noDraw {Z : Type} {V : Z → Type} {o} {c : Prog Z V α} {n} (h : Law.Plain o c n) : NoDraw c := by
  induction c generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact fun v => ih v (h.2.2 v)
variable {F} {names : κ.Node → Finset κ.Digest} {c ν : ℕ}
theorem carry_calls (o : Probe (Point κ) ⊕ Empty → Bool) (b : Bool) (k : ℕ) (ho : ∀ x, o (.inl (.look (.inl x))) ≤ b ∧ b.toNat ≤ k)
    (h₂ : ∀ x, (o (.inl (.look (.inr (.inl x))))) ≤ b) (hk : 1 ≤ k) (hc : ∀ a, Law.Plain (fun _ => true) (F.code a) k ∨ (b = false ∧ NoDraw (F.code a)))
    (ω : Draws κ) (mv s) : ((answer F Γ H E plainHook ω (.inr mv) s).via (carry spot part' false g)).Calls o (k * most κ b) := by
  simp only [answer, via_map, via_serve]
  refine Prog.Calls.map (Prog.Calls.serve (o := mark b) ?_ (drive_calls F Γ H E b _ _ _ _ _) _)
  have le : ∀ {a b : Bool}, a ≤ b → a.toNat ≤ b.toNat := by decide
  rintro (a | a | y) l
  · exact a.elim
  · simp only [resolve, via_map, via_via]
    refine Prog.Calls.map ?_
    have one {u : Prog κ.Node (fun _ => κ.Digest) κ.Digest} {n} (h : Law.Plain (fun _ => true) u n ∨ (b = false ∧ NoDraw u)) :
        (u.via fun x => (Late.below (.hash x)).via (carry spot part' false g)).Calls o (n * b.toNat) := by
      induction u generalizing n with
      | ret => trivial
      | draw => exact h.elim (·.elim) (·.2.elim)
      | ask x f ih =>
        have := le (ho x).1
        refine ⟨?_, fun r => (ih r.1 (n := n - 1) (h.imp (·.2.2 _) fun h => ⟨h.1, h.2 _⟩)).mono ?_⟩
        · rcases h with h | h
          · exact this.trans (Nat.le_mul_of_pos_left _ h.2.1)
          · rw [h.1] at this ⊢; exact this
        · show _ ≤ _ - (o (.inl (.look (.inl x)))).toNat
          rw [Nat.sub_mul]; omega
    exact one (hc a)
  · refine Prog.Calls.mono (a := (mark (Q := Empty) b (.inr (.inr y))).toNat) ?_ (Nat.le_mul_of_pos_left _ hk)
    cases y
    exacts [⟨le (ho _).1, fun _ => trivial⟩, ⟨le (h₂ _), fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩, trivial, trivial]
theorem mean_wins {X Y W : Type} [Fintype Y] [Nonempty Y] (c : Prog X (fun _ => Y) (Unit × W)) (win : W → Prop) :
    mean (lazy (fun _ => unif Y) c fun _ => none) (fun r => Common.ind (win r.2)) =
      mean (lazy (fun _ => unif Y) (c >>= fun r => pure (decide (win r.2))) fun _ => none) fun b => Common.ind (b = true) := by
  rw [lazy_ro, lazy_ro, mean_map, mean_map, mean_lawWith_seq]
  exact congrArg _ (funext fun r => by rw [mean_lawWith_pure]; simp)
theorem chance_mean {W X Y T : Type} [Fintype Y] [Nonempty Y] (G : HashChain.Game W X Y T) (P) {e : ℝ} (h : HashChain.chance G P ≤ e) :
    (mean G.ω fun w => mean (lazy (fun _ => unif Y) ((P w).serve HashChain.answer ∅) fun _ => none) fun r => Common.ind (G.Wins w r.2)) ≤ .ofReal e := by
  refine le_trans (le_of_eq ?_) ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (ENNReal.toReal_nonneg.trans h)).2 h)
  rw [← Engine.Luck.mean_true]
  exact (congrArg _ (funext fun w => mean_wins _ _)).trans (mean_bind _ _ _).symm
/-- What a run keeps, the second part if its nonces differ. -/
def Lasts (F : Format κ) (γ : Point κ → Val κ) (g : (z : Far κ) → z.Out) (ω : Draws κ) (s : State κ) : Prop :=
  InShape F s ∧ (Function.Injective ω.2 → Kept F (tab γ g) ω.2 s ∧ (Bound s.log → Dealt ω s))
theorem holds_empty (γ g) (ω : Draws κ) : Lasts F γ g ω .empty := ⟨inShape_empty F, fun _ => ⟨kept_empty F _ _, by simp [Dealt, State.empty]⟩⟩
theorem holds_step {Γ : Suite} (G : Γ.Good) (hK : Keeps) (hF : ∀ a, NoDraw (F.code a)) (γ g) (b : Bool) (ω : Draws κ) (x s D) (h : Lasts F γ g ω s.1) :
    ∀ r ∈ (lawWith (trail γ g b) (answer F Γ H E plainHook ω x s) D).support, Lasts F γ g ω r.1.2.1 := fun r hr => by
  refine ⟨trail_leaves γ g _ (fun _ => rfl) _ (shaped_kept F Γ H E (tab γ g) plainHook ω x s h.1) D r hr, fun hν => ?_⟩
  have a := trail_leaves γ g _ (fun _ => rfl) _ ((hK p κ F Γ G H E _ _ _ hF).1 (tab γ g) plainHook ω x s hν (h.2 hν).1) D r hr
  refine ⟨a.1, fun B => ?_⟩
  have B' := bound_suffix a.2 B
  exact trail_leaves γ g _ (fun _ => rfl) _ (host_dealt F Γ H E plainHook (tab γ g) x ((h.2 hν).1.2.2 B') ((h.2 hν).2 B')) D r hr
theorem Lasts.wins {Γ : Suite} (ok : F.Ok names c ν) {γ g} {ω : Draws κ} {s : State κ} {D} (h : Lasts F γ g ω s) (K : ∀ e ∈ s.log, Backed F γ g D e)
    (b : Function.Injective ω.2 ∧ Luck Γ H E s) : (game F names Γ H E g (sizes κ Γ c ν).l).Wins ω D :=
  luck_wins ok b.1 (h.2 b.1).1.2.2 (h.2 b.1).2 h.1.shaped K b.2
theorem chained_of (hK : Keeps) : Chained := by
  intro p κ F names c ν H E 𝒜 a e _ ok ha rule
  have hF a := noDraw (ok.plain a)
  have hc : 1 ≤ c := by
    obtain ⟨y, hy, -⟩ := ok.root (fun _ => default) (.body [])
    exact (List.length_pos_of_mem hy).trans_le (length_reads _ (ok.plain _))
  let W (g : (z : Far κ) → z.Out) (w : Draws κ) := Late.Chain.relay spot part' oracles (answer F gyre H E plainHook w) (State.empty, ()) g
  have pw (t : Probe (Point κ) → Bool) (ht : ∀ x, t (.ask x) = true) (g w x s) (hx : oracles x) : ∃ f, Law.Plain (Sum.elim t fun _ => true) f 1 ∧
      (W g w).answer x s = (·, s) <$> f ∧ (¬ hashes x → Law.Calls (fun _ => true) ((W g w).answer x s) 0) := by
    rcases x with x | mv
    swap; · cases hx
    cases x with
    | hash n => exact ⟨.ask (.inl (.ask (.inl n))) fun y => .ret y.1, ⟨ht _, one_pos, fun _ => trivial⟩, rfl, fun h => (h rfl).elim⟩
    | kappa k sid i l => exact ⟨.ask (.inl (.ask (.inr (.inl (k, sid, i, l))))) fun y => .ret y.1, ⟨ht _, one_pos, fun _ => trivial⟩, rfl, fun h => (h rfl).elim⟩
    | challenge d => exact ⟨.ask (.inl (.ask (.inr (.inr d)))) fun y => .ret y.2, ⟨ht _, one_pos, fun _ => trivial⟩, rfl, fun h => (h rfl).elim⟩
    | stream k sid i l => exact ⟨.ret (g (.inl (k, sid, i, l))), trivial, rfl, fun _ => trivial⟩
    | pad k sid d u i l =>
      cases k with
      | some k => exact ⟨.ret (g (.inr (some k, sid, d, u, i, l))), trivial, rfl, fun _ => trivial⟩
      | none =>
        simp only [W, Late.Chain.relay, answer]
        split
        · exact ⟨.ret (g (.inr (none, sid, d, u, i, l))), trivial, rfl, fun _ => trivial⟩
        · exact ⟨.ret (0 : Fq), trivial, rfl, fun _ => trivial⟩
  have own (t : Probe (Point κ) → Bool) (ht : ∀ x, t (.ask x) = true) (g w) (o : Probe (Point κ) → Bool) (n : ℕ)
      (h : ∀ mv s, ((W g w).answer (.inr mv) s).Calls (Sum.elim o fun _ => false) n) : (W g w).Fits oracles t o 𝒜 1 (n * a) := by
    refine fits_of_own _ (fun x s hx => (pw t ht g w x s hx).imp fun f b => ⟨b.1, b.2.1⟩)
      (Engine.own_of (d := Sum.isRight) (fun x s hx => ?_) 𝒜 _ a _ ha le_rfl)
    rcases x with x | mv
    · cases hx
    · simpa using h mv s
  have all (g) : HashChain.chance (game F names gyre H E g (sizes κ gyre c ν).l) (fun w => (fun _ => ()) <$> (W g w).run 𝒜) ≤ e := by
    refine rule _ _ _ _ _ (W g) (game_ok gyre H E ok g) fun w => ⟨own _ (fun _ => rfl) g w (fun _ => true) (perMove κ c) fun mv s => ?_,
      own _ (fun _ => rfl) g w (fun y => (partOf y.point).isSome) (p.N + 1) fun mv s => ?_,
      fun x s hx => (pw (fun _ => true) (fun _ => rfl) g w x s hx).choose_spec.2.2⟩
    · refine (carry_calls gyre H E g _ true c (fun _ => ⟨le_rfl, hc⟩) (fun _ => le_rfl) hc (fun a => .inl (ok.plain a)) w mv s).mono ?_
      unfold perMove most
      exact (Nat.mul_le_mul_left c (by simp; omega)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact (carry_calls gyre H E g _ false 1 (fun _ => ⟨le_rfl, by simp⟩) (fun _ => le_rfl) le_rfl (fun a => .inr ⟨rfl, hF a⟩) w mv s).mono
        (by simp [most])
  rw [luckChance, Env.pr_eq_mean]
  refine ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (all fun _ => Classical.arbitrary _)) ?_
  rw [← Env.law_true, ← mean_ind_true, Env.law_map, mean_map, play, Env.law_sample_seq, mean_bind]
  simp only [Env.law_map, mean_map]
  exact bad_fixed spot part' oracles In.law spot_inj spot_law _ (answer F gyre H E plainHook) (State.empty, ())
    (bad := fun ω s => Function.Injective ω.2 ∧ Luck gyre H E s.1) (win := fun g => (game F names gyre H E g (sizes κ gyre c ν).l).Wins)
    (fun ω γ g s D => Lasts F γ g ω s.1 ∧ ∀ e ∈ s.1.log, Backed F γ g D e)
    (fun ω γ g x s D h r hr => ⟨holds_step H E Engine.gyreGood hK hF γ g _ ω x s D h.1 r hr, trail_answer F gyre H E γ g hF ω x s D h.2 r hr⟩)
    (fun ω γ g s D h b => h.1.wins H E ok h.2 b) (fun ω _ _ => ⟨holds_empty _ _ ω, by simp [State.empty]⟩) 𝒜 fun g => chance_mean _ _ (all g)
end Chain
theorem begins : Begins := fun _ _ F H E 𝒜 N g => Chain.starts F H E 𝒜 N g
theorem settles_of (hR : Records) (hC : Chained) : Settles := fun p κ F names c ν H E 𝒜 NG N a e hp ok ha rule =>
  ⟨(hR p κ F H E 𝒜 NG N hp fun a => Chain.noDraw (ok.plain a)).trans (add_le_add_right (hC p κ F names c ν H E 𝒜 a e hp ok ha rule) _),
    fun g => begins p κ F H E 𝒜 N g⟩
end Gyre.Records.Late
