import Block.Joined.Witness.Path
import Block.Joined.Witness.Silent
/-! # The goal of delivery tells a relay with silent signers from the honest one

The relay below runs key generation and a block on the engine, loads no block, and hands the coordinator the values 0. It meets the
plain goal `Model.delivered` on the path of zeros, and it never meets the goal of `Delivers`. -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (row)
open Block.Witness (caps Relay com level look table mem_pure mem_of_eq)
open MoulinBlock.Engine.Witness (roundsAt roll)
open MoulinUnaided.Joined (ofCoins_bind')
variable [ps : Params]

/-- The rounds after the block, in which both signers stay silent on the request. -/
def hollow (key : Key) (k : kit.Pub) (msg : Bytes) : Relay Unit := do
  both 4 (.inl (.other (.batch 2 0 {0, 1} k))); both 5 (.inl (.sign (request key msg (0 : Tn))))
  let _ ← go 0 6 (.inl (.coordinate (request key msg (0 : Tn)))); let _ ← go 0 6 (.inr (.last 0 0 0))
def junk (msg : Bytes) : Player (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 6⟩, request k msg (0 : Tn))) <$> OptionT.run do
    let key ← opening
    let y ← batched 2 loaded ⟨2, key, 0, 0⟩ (0 : Tn)
    later (hollow key y.1 msg); pure key
def Tells : Prop := ∀ msg, (0 < played caps pair ∅ 2 (model caps).delivered 4 fun _ => junk msg) ∧
  played caps pair ∅ 2 built 4 (fun _ => junk msg) = 0
omit ps in
/-- **The goal tells this relay from the honest one**, which the plain goal does not, at both parameter sets. -/
def Junk : Prop := @Tells .small ∧ @Tells .large

abbrev Shy {α : Type} (p : Relay α) : Prop := p.Calls (opens 0) 0
theorem Shy.bind {α β : Type} {p : Relay α} {f : α → Relay β} (h : Shy p) (h' : ∀ a, Shy (f a)) : Shy (p >>= f) := Prog.Calls.bind h h'
theorem shy_go {i n x} (h : opens (Q := caps) 0 (.step i n x) = false := by rfl) : Shy (go i n x) := .map (.call_zero h 0)
theorem shy_look (y) : Shy (look y) := .call_zero rfl 0
theorem shy_round {n x p} (h : ∀ i, opens (Q := caps) 0 (.step i n x) = false) : Shy (round n x p) :=
  .bind (shy_go (h 0)) fun _ => .bind (shy_go (h 1)) fun _ => .bind (shy_look _) fun _ => trivial
theorem shy_both {n x} (h : ∀ i, opens (Q := caps) 0 (.step i n x) = false) : Shy (both n x) :=
  .bind (shy_go (h 0)) fun _ => .bind (shy_go (h 1)) fun _ => trivial
theorem shy_vow {n x p} (h : ∀ i, opens (Q := caps) 0 (.step i n (.inr x)) = false) : Shy (vow n x p) :=
  .bind (shy_go (h 0)) fun _ => .bind (shy_go (h 1)) fun _ => .bind (shy_look _) fun _ => .bind (shy_look _) fun _ =>
    .bind shy_go fun _ => .bind shy_go fun _ => trivial
theorem shy_keygen : Shy keygen := .bind (shy_round fun _ => rfl) fun _ => .bind (shy_round fun _ => rfl) fun _ =>
  .bind (shy_vow fun _ => rfl) fun _ => .bind (shy_round fun _ => rfl) fun _ => .bind (shy_vow fun _ => rfl) fun _ =>
    .bind (shy_both fun _ => rfl) fun _ => trivial
theorem junk_calls (msg) : (junk msg).Calls (lifted (opens 0)) 0 := by
  have seq {α β} {p : OptionT Player α} {k : α → OptionT Player β} (e : p.run.Calls (lifted (opens 0)) 0)
      (h : ∀ r, (k r).run.Calls (lifted (opens 0)) 0) : (p >>= k).run.Calls (lifted (opens 0)) 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e fun r => by cases r; exacts [trivial, h _]
  let T {β : Type} (p : Coin.Prog (Play caps pair ∅ 2) MoulinBlock.Engine.Move.Reply β) := (ofCoins p).Calls (lifted (opens 0)) 0
  have bind {β γ : Type} {p : Coin.Prog _ _ β} {g : β → Coin.Prog _ _ γ} (u : T p) (h' : ∀ x, T (g x)) : T (p >>= g) := by
    show (ofCoins (p >>= g)).Calls _ _
    rw [ofCoins_bind']; exact u.bind (a := 0) (b := 0) h'
  have each {β γ : Type} {g : β → Coin.Prog _ _ γ} (u : ∀ x, T (g x)) (l : List β) : T (l.mapM g) := by
    induction l with
    | nil => trivial
    | cons a l ih => rw [List.mapM_cons]; exact bind (u a) fun _ => bind ih fun _ => trivial
  have rl {β : Type} {l d} {f : ℕ → _ → Coin.Prog _ _ β} (u : ∀ c j, T (f c j)) : T (roll l d f) := by
    rw [roll, map_eq_pure_bind]; exact bind (each (fun _ => u ..) _) fun _ => trivial
  have fold {β γ : Type} {g : β → γ → Coin.Prog _ _ β} (u : ∀ b x, T (g b x)) (l : List γ) (b) : T (l.foldlM g b) := by
    induction l generalizing b with
    | nil => trivial
    | cons a l ih => rw [List.foldlM_cons]; exact bind (u ..) ih
  have ses (o t v) : (session (Q := caps) (Z := pair) (C := ∅) (R := 2) o t v).Calls (lifted (opens 0)) 0 :=
    Prog.Calls.bind (a := 0) (b := 0) (bind (rl fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) fun _ =>
      fold (fun _ _ => rl fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _) fun _ => .call_zero rfl 0
  have stop {α} {p : Relay α} (u : Shy p) : Shy (Witness.Stops.stopping p) := by
    induction p with
    | ret a => trivial
    | draw d k ih => exact fun b => ih b (u b)
    | ask x k ih => exact ⟨u.1, fun r => .ite trivial (by simpa using ih r (by simpa using u.2 r))⟩
  have lat {α} {p : Relay α} (u : Shy p) : (later p).run.Calls (lifted (opens 0)) 0 :=
    (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ((Prog.Calls.call _).mono (one_mul _).ge).map) (stop u)).mono (one_mul _).le
  exact Prog.Calls.map (seq (seq (ses ..) fun _ => lat shy_keygen) fun _ => seq (seq (ses ..) fun _ => seq (.map (.call_zero rfl 0)) fun _ =>
    seq (.call_zero rfl 0) fun _ => seq trivial fun _ => trivial) fun _ => seq (lat (.bind (shy_both fun _ => rfl) fun _ =>
      .bind (shy_both fun _ => rfl) fun _ => .bind shy_go fun _ => .bind shy_go fun _ => trivial)) fun _ => trivial)
theorem bare_hollow (key k msg) : Bare (hollow key k msg) :=
  .bind (bare_both ..) fun _ => .bind (bare_both ..) fun _ => .bind (bare_go ..) fun _ => .bind (bare_go ..) fun _ => trivial
theorem two_start {live cmd c n k notes M₀ M₁ m₀ m₁ b b₀ b₁ B B₀ B₁ t} (one : Witness.One cmd) (A : At cmd c k notes (two M₀ M₁) b B)
    (e : t = cmd n) (new : (0, n) ∉ k ∧ (1, n) ∉ k) (ho : ∀ i, Open caps live (.step i n (.inl t)))
    (h : (((none, []), m₀), (b₀, 0), B₀) ∈ (Run 0 (M₀.step 0 n (.inl t)) (b, 0) B).support)
    (h' : (((none, []), m₁), (b₁, 0), B₁) ∈ (Run 1 (M₁.step 1 n (.inl t)) (b₀, 0) B₀).support) :
    Can live (both n (.inl t)) c fun _ c' => At cmd c' ((1, n) :: (0, n) :: k) notes (two m₀ m₁) b₁ B₁ :=
  (can_go one A (fun _ q => by cases q; exact ⟨e, new.1⟩) (ho 0) ((two_zero M₀ M₁).symm ▸ h)).then fun _ _ ⟨_, A⟩ =>
    (can_go (o := none) (l := []) (m' := m₁) (b' := b₁) (B' := B₁) one A (fun _ q => by cases q; exact ⟨e, by simpa [bump] using new.2⟩) (ho 1)
      (by rw [update_of_ne one_ne_zero, two_one]; exact h')).then fun _ _ ⟨_, A⟩ => .pure (by rwa [two_set, bump_two] at A)
theorem tells (hA : Accepts row (2 ^ 41) 0) : Tells := fun msg => by
  refine ⟨chance_pos (.map (leads_opening.goes fun _ _ o => ?_)),
    silent _ _ _ _ 0 _ (notMem_empty 0) (fun _ => junk_calls msg) fun _ => Leaves.map _ (Leaves.of_forall (fun _ => mem_insert_self ..) _)⟩
  obtain ⟨x, rfl, f, G, X, B, K, Tr, F, go⟩ := leads_loaded hA msg o
  refine Leads.goes go ?_
  rintro _ ⟨m, w, ⟨g, live⟩, coins⟩ ⟨rfl, lv, b, b₁, b₂, b₃, A⟩
  refine Leads.goes (Can.leads (P := fun _ c => True ∈ (fixed table ((model caps).delivered
    (⟨hold x, 0, 6⟩, request (keyOn x) msg (0 : Tn)) c)).support) ?_ (bare_hollow ..) m w coins) ?_
  swap; · rintro _ _ ⟨c, h, rfl⟩; exact .pure h
  have no (i) : (bm level f G x i []).step i 5 (.inl (.sign (request (keyOn x) msg (0 : Tn)))) = (bm level f G x i []).quiet := by
    simp only [Machine.step, Machine.start, request]
    exact if_neg fun ⟨⟨_, h, _⟩, _⟩ => nomatch h
  have still (i z B) : (((none, []), bm level f G x i []), z, B) ∈
      (Run i ((bm level f G x i []).step i 5 (.inl (.sign (request (keyOn x) msg (0 : Tn))))) z B).support := by rw [no]; exact mem_pure _
  obtain ⟨_, e₀⟩ := b₀ (f := f) (x := x) (k := level) 0 b (by simp [Prep.may, b₁, b₃, clean, Task.S]; rfl) b₂ B
  obtain ⟨_, e₁⟩ := b₀ (f := f) (g := G) (x := x) (k := level) 1 (b.give 0 2 false G)
    (by simp [Prep.may, Prep.give, b₁, b₃, clean, Task.S]; rfl) (by simp [Prep.give]) _
  refine (two_start (n := 4) (t := .other (.batch 2 0 {0, 1} level)) (one msg) A rfl (by decide) (fun _ => trivial) e₀ e₁).then fun _ _ A => ?_
  refine (two_start (n := 5) (t := .sign (request (keyOn x) msg (0 : Tn))) (one msg) A rfl (by decide) (fun _ => lv) (still 0 _ _) (still 1 _ _)).then fun _ _ A => ?_
  refine (can_go (x := .inl (.coordinate (request (keyOn x) msg (0 : Tn)))) (i := 0) (n := 6) (o := none) (l := []) (one msg) A
    (fun t e => by cases e; exact ⟨rfl, by decide⟩) trivial (mem_pure _)).then fun _ _ ⟨_, A⟩ => ?_
  have hZ : Moulin.reduce 0 + liftVec kit.size.lift₁ (0 : Vec 5 Fp × Vec 6 Fp).1 0 = 0 := by
    rw [Prod.fst_zero, show liftVec (n := 5) kit.size.lift₁ 0 0 = 0 from funext fun _ => Witness.lift_zero _, add_zero]
    exact funext fun _ => by simp [Moulin.reduce]
  have fin (z B) : (((none, [.signature (Witness.sig0 (Witness.pick0 0).offset)]),
      ((bm level f G x 0 []).set 6 (Run.gathering (keyOn x) msg)).set 6 none), z, B) ∈
      (Run 0 (((bm level f G x 0 []).set 6 (Run.gathering (keyOn x) msg)).step 0 6 (.inr (.last 0 0 0))) z B).support := mem_of_eq (by
    simp only [Machine.step, Witness.set_runs]
    exact g₁ msg (keyOn_snd x) _ _ _ _ (by rw [Witness.pub_zero, Witness.unpack_zero, add_zero]) hZ _ _)
  simp only [two_zero] at A
  exact (can_msg (one msg) A (fin _ _)).then fun _ _ ⟨_, A⟩ => .pure (noted (rest := []) A.told nofun)
omit ps in
theorem junk_fails : Junk := ⟨@tells .small (@admitted .small).1, @tells .large (@admitted .small).2⟩
end Block.Joined.Path
