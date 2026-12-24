import Glaze.Game.Quantum.Proof.Pool.TiedCalls
/-! # Step 3 of a pool on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid pooling triple Triple)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
namespace Links
variable {s s' : Under Γ} {t t' : Over Γ} {c c' : Clerk Γ} {p p' p₂ p₂' : Seat Γ} {σ : Ext} {co : CoinSt Γ} {b b₁ : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))}
/-- A step that opens no secret and writes no point. -/
theorem reseat (B : Core g C K k s c t) (a : Later c s.2.2.value s.2.1 c' s'.2.2.value s'.2.1)
    (others : ∀ j id', ¬ (j = i ∧ id' = id) → s'.1.seats j id' = s.1.seats j id' ∧ t'.1.seats j id' = t.1.seats j id' ∧
      c'.chair j id' = c.chair j id' ∧ s'.2.1.lam (id', j) = s.2.1.lam (id', j))
    (e₁ : s'.1.seats i id = some p₂) (e₂ : t'.1.seats i id = some p₂') (z : Sits g C K c' s'.2.2.value s'.2.1 i id p₂ p₂')
    (board : t'.1.board = s'.1.board) (joins : t'.1.joins = s'.1.joins) (tr : s'.1.tr.getD (g.tr k) = g.tr k) (tr' : t'.1.tr.getD (g.tr k) = g.tr k)
    (coins : ∀ id, t'.2.1.coins id = (s'.2.1.coins id).map (moved g C K id)) (lam : t'.2.1.lam = s'.2.1.lam)
    (fit : ∀ id q, s'.2.1.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16)
    (lists : c'.toLists = s'.2.2.toLists) (keys : s'.2.2.K = K) (key : c'.key = k) (pair : ∀ l ∈ C, ∀ i, c'.pair l i = pairKey K l i)
    (marks : Marks g C (Owner c') c' s'.2.2.value s'.2.2.listed) (w : c'.written = c.written) (tab : t'.2.2 = t.2.2) (o : c'.opened = c.opened)
    (t₀ : Tossed g k c' id p₂) (t₁ : Checked c' id p₂) : Core g C K k s' c' t' where
  toBase := B.toBase.next i id a others (.inr ⟨p₂, p₂', e₁, e₂, z⟩) board joins tr tr' coins lam fit lists keys key pair marks
    (tab ▸ B.pages.later a B.marks marks w)
  tossed j id' p₀ h := by
    by_cases u : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := u; exact Option.some.inj (e₁.symm.trans h) ▸ t₀
    · exact B.tossed' a marks ((others j id' u).1 ▸ h) fun _ => by rw [o]
  checked j id' p₀ h := by
    by_cases u : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := u; exact Option.some.inj (e₁.symm.trans h) ▸ t₁
    · exact B.checked' a marks ((others j id' u).1 ▸ h) fun _ => by rw [o]
/-- A refused step notes the hash of the key on the left. -/
theorem noted (B : Core g C K k s c t) (m : Kin s.2.2 b₁) : Core g C K k ({ s.1 with tr := some (g.tr k) }, s.2.1, b₁) c t :=
  Core.kin (b := s.2.2) ⟨{ B.toBase with tr := rfl }, B.tossed, B.checked⟩ m
variable {own : Party Γ.ρ → Label Γ → Dig → Prop} {value : Label Γ → Ext} {listed : Set (Label Γ × Dig)} {h : Label Γ} {cm : Dig}
/-- The layered game finds the commitment that stands for a known one. -/
theorem standing_tab (m : Marks g C own c value listed) {x} (e : Known c h cm x) (ne : h.1 ≠ 2) :
    g.tab (h, 0, (c.standing h cm x).2) = (c.standing h cm 0).1 := by
  unfold Clerk.standing
  rcases u : c.stand (h, cm) with _ | y
  · have made := e.2.resolve_right fun v => v u
    have sec := e.1
    rw [Lists.secret, if_pos made] at sec
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 sec
    obtain ⟨-, a, v, -⟩ := m.made h cm made
    simp only [Option.elim_none]
    rw [(m.opened h o ho).2.1, a, v ne, shiftOf, if_neg ne, sub_zero]
  · exact (m.stand h cm y u).2.1.symm
theorem standing_eta (x) : c.standing h cm x = ((c.standing h cm 0).1, (c.standing h cm x).2) := by
  unfold Clerk.standing; cases c.stand (h, cm) <;> rfl
/-- Openings that fit with no flag are the known secrets. -/
theorem known (m : Marks g C own c value listed) (z : Sits g C K c value co i id p p') (two : 2 ≤ p.step) {kind : Fin 3} (ne : kind ≠ 2)
    {x : Party Γ.ρ → B32} (f : ∀ l ∈ p.set, Fine c.toLists (kind, id, l) 0 (x l) (linePart kind (p.lines l))) :
    (∀ l ∈ p.set, Known c (kind, id, l) (linePart kind (p.lines l)) (x l)) ∧
      ∃ y, c.secrets kind id p.set (fun l => linePart kind (p.lines l)) = some y ∧ ∀ l ∈ p.set, y l = x l := by
  have a (l) (hl : l ∈ p.set) : Known c (kind, id, l) (linePart kind (p.lines l)) (x l) :=
    ⟨(f l hl).secret ((z.lines two l hl kind ne).1.imp_right m.seen), (z.lines two l hl kind ne).1⟩
  exact ⟨a, _, if_pos fun l hl => by rw [(a l hl).1]; simp, fun l hl => by dsimp only; rw [(a l hl).1]; rfl⟩
/-- The look-ups of the party in the layered game. -/
theorem gives_looksR (m : Marks g C own c value listed) (z : Sits g C K c value co i id p p') (two : 2 ≤ p.step) {kind : Fin 3} (ne : kind ≠ 2)
    {x : Party Γ.ρ → B32} (a : ∀ l ∈ p.set, Known c (kind, id, l) (linePart kind (p.lines l)) (x l)) (co') : ∃ v,
    Gives (lowR g C K) (· = (co', T, ())) (forMembers p'.set 0 fun l => sec (.ask ((kind, id, l), 0, (c.standing (kind, id, l) (linePart kind (p.lines l)) (x l)).2))) v ∧
      ∀ l ∈ p'.set, v l = linePart kind (p'.lines l) :=
  ⟨_, .members fun _ _ => gives_askR _, fun l hl => by
    rw [if_pos hl, (z.lines two l (z.set ▸ hl) kind ne).2]; exact standing_tab m (a l (z.set ▸ hl)) ne⟩
theorem triple_sum (lam : Four) (x y : Coin) : triple lam (x + y) = triple lam x + triple lam y := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · simp only [triple, Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · simp only [triple, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]; abel
variable (g C) in
def linkOf (q : Coins Γ) (id : B32) (i : Party Γ.ρ) (lam : Four) (n : ℕ) : Triple := if n < q.blocks * Γ.ρ.K then triple lam (partOf g C q id i n) else 0
theorem law_link {ω : Type} {h : Host (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) ω} {N : ω → Prop} {q} (e : co.coins id = some q) (hi : i ∉ C)
    (ht : i ∈ q.taken) (fr : co.lam (id, i) = none) (lam) (a : ∀ n, Gives h N (Hybrid.part (R := Rest.Ans) C q id i n) (partOf g C q id i n)) :
    Gives h N (coinLayer (R := Rest.Ans) C false (.inl (.link i id lam)) co) (linkOf g C q id i lam, { co with lam := update co.lam (id, i) (some lam) }) := by
  rw [coinLayer, e, Option.elim_some, if_pos ⟨hi, ht, by rw [fr]; rfl⟩]
  exact ((Gives.each fun n => a n).map _).as (Prod.ext (funext fun n => by dsimp only [linkOf]; split_ifs <;> rfl) rfl)
theorem trip_eq (z : Sits g C K c value co i id p p') {q} (e : co.coins id = some q) (lam n) :
    linkOf g C (moved g C K id q) id i lam n + triple lam (p'.known n) = linkOf g C q id i lam n + triple lam (p.known n) := by
  obtain ⟨q₀, e₀, x, y, -, -, u⟩ := z.coins
  obtain rfl := Option.some.inj (e.symm.trans e₀)
  unfold linkOf
  rw [z.known n, show (moved g C K id q).blocks = q.blocks from rfl]
  split_ifs with v
  · rw [partOf_moved u, x, ← y, triple_sum, triple_sum]; abel
  · rw [surplus, if_neg fun w => v (y ▸ w.1), add_zero]
end Links
open Links
theorem stepped_pool3 (x) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool3 id x))) := by
  refine stepped_pool rfl (fun _ e => nomatch e) fun w c s d q p p' a e₁ e₂ z one ec f => ?_
  have B := a.core
  rw [Kit.middle, e₁, Option.elim_some, clerkPool, Clerk.before]
  dsimp only
  by_cases two : p.step = 2
  swap
  · rw [if_neg two, if_neg (by rw [f.step]; omega)]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, B, a.owed⟩
  rw [if_pos two, if_pos (by rw [f.step]; omega), law_throughPool 0 _ z.honest e₁ B.tr, pooling, lawWith_seq, PMF.map_bind, bind_map_left, lawWith_seq,
    f.set, f.lines]
  refine (looks B.lists 0 p.set (fun l => (0, x l)) _ s).bind (fun r h y hy => ?_) ?_
  · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact lawWith_inv (stays_low 0) _ h v hv
  rintro ⟨cms, _, b₁, _⟩ ⟨ok, d₁, _⟩ - ⟨⟨rfl, m, rfl⟩, rfl, fit, fine⟩
  dsimp only at fit fine m ⊢
  by_cases pass : ok
  swap
  · rw [if_neg pass, if_neg fun v => pass (fit.2 v.2), lawWith_pure, PMF.pure_map]
    exact .pure fun _ => ⟨rfl, rfl, .refl _, noted B m, a.owed⟩
  obtain ⟨kn, y, sec, ey⟩ := known B.marks z two.ge (kind := 0) (by decide) (x := x) fun l hl => by
    have := fine l hl; rwa [fit.1 pass l hl, ← B.lists] at this
  obtain ⟨sd, wr⟩ := Option.ne_none_iff_exists'.1 (B.tossed i id p e₁ two.ge y sec)
  rw [onSet_congr fun l hl => by rw [ey l hl]] at wr
  obtain ⟨-, tb, lk, n, sz, outs⟩ := B.pages.toss _ _ _ _ wr
  obtain ⟨lam, wl⟩ := Option.ne_none_iff_exists'.1 lk
  obtain ⟨q₀, ec₀, set₀, size₀, taken, mem, -⟩ := z.coins
  have free := z.free (by omega)
  rw [if_pos pass, if_pos ⟨two, fit.1 pass⟩]
  -- the left side
  obtain ⟨⟨_, b₂, _⟩, ⟨rfl, m₂, rfl⟩, l₂⟩ := (gives_writtenL (g := g) (C := C) (D := D) (σ := 0) (co := w.2.2.1) (d := d₁) rfl (B.lists ▸ wr)).then'
    (s := (w.2.2.1, b₁, d₁, ())) ⟨rfl, m, rfl⟩
  obtain ⟨⟨_, b₃, _⟩, ⟨rfl, m₃, rfl⟩, l₃⟩ := (gives_writtenL (g := g) (C := C) (D := D) (σ := 0) (co := w.2.2.1) (d := d₁) (z := .link sd) rfl
    (B.lists ▸ wl)).then' (s := (w.2.2.1, b₂, d₁, ())) ⟨rfl, m₂, rfl⟩
  obtain ⟨⟨b₄, _⟩, ⟨m₄, rfl⟩, l₄⟩ := law_link ec₀ z.honest taken free lam (gives_partL (g := g) (D := D) (σ := 0) (b := w.2.2.2) (d := d₁) z.honest q₀ id)
    (b₃, d₁, ()) ⟨m₃, rfl⟩
  rw [l₂, l₃, lawWith_seq, law_coinL, l₄, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  -- the right side
  obtain ⟨v, gv, ev⟩ := gives_looksR (T := s.2.2.2) B.marks z two.ge (kind := 0) (by decide) kn s.2.2.1
  have ein : (onSet p'.set fun l => ((p'.lines l).1, (p'.lines l).2.1, (c.standing (0, id, l) (p.lines l).2.1 (x l)).2)) =
      tossIn c id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, x l)) := funext fun l => by
    unfold tossIn onSet
    rw [z.set]
    split_ifs with hl
    · rw [Option.map_some, standing_eta]; dsimp only; rw [z.root]; exact congrArg (fun u => some (_, u, _)) (z.lines two.ge l hl 0 (by decide)).2
    · rfl
  have r₄ := (law_link (co := s.2.2.1) ((B.coins id).trans (congrArg _ ec₀)) z.honest taken (B.lam ▸ free) lam
    (gives_partR (g := g) (K := K) (T := s.2.2.2) z.honest _ id)).law
  dsimp only
  rw [lawWith_seq, law_passed (x := .pool3 id _) rfl (fun _ e => nomatch e) z.honest e₂ B.tr', pooling]
  erw [gv.then_eq]
  rw [if_pos ⟨z.step.trans two, ev⟩, ein, (gives_writtenR rfl tb).then_eq,
    (gives_writtenR (z := .link sd) rfl ((B.pages.under _ (by simp [seedOf])).trans wl)).then_eq, lawWith_seq, law_coinR, r₄, PMF.pure_map, PMF.pure_bind,
    lawWith_pure, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [ec, Option.getD_some, Clerk.after, lawWith_map, B.key, (gives_hash _).then_eq, lawWith_pure, PMF.pure_map]
  erw [show c.written (.toss (g.tr k) id (onSet q.set fun l => ((q.lines l).1, (q.lines l).2.1, x l))) = some sd by rw [f.set, f.lines]; exact wr]
  have et := funext (trip_eq z ec₀ lam)
  have sh (e : c.made (2, id, i) ≠ none) : False := by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, -, -, q', e', five⟩ := B.marks.made _ _ e
    have := five rfl
    rw [← Option.some.inj (ec.symm.trans e'), f.step] at this; omega
  refine .pure fun _ => ⟨?_, rfl, .logged _ rfl _, ?_, a.owed.sit rfl e₁ (seats_sit ..) (fun j id' u => seats_sit_ne _ _ u) rfl rfl
    (by show 1 ≤ 3; decide) (by show 3 ≠ 7; decide)⟩
  · simp only [Option.getD_some, z.size, trip_eq z ec₀]
  have mk := (B.marks.sit (q := { q with step := 3, seed := sd }) fun e => (sh e).elim).owners
    (Owner.sit (q := { q with step := 3, seed := sd }) fun q' e _ => ⟨by show 2 ≤ 3; decide, by rw [← Option.some.inj (ec.symm.trans e)]⟩)
  have la : Later c w.2.2.2.value w.2.2.1 (c.sit i id { q with step := 3, seed := sd }) w.2.2.2.value
      { w.2.2.1 with lam := update w.2.2.1.lam (id, i) (some lam) } :=
    { (Later.sit (value := w.2.2.2.value) (co := w.2.2.1) fun e => (sh e).elim) with coins := (Later.refl (c := c) (value := w.2.2.2.value)).coins }
  refine Core.kin (b := w.2.2.2) (reseat B la (fun j id' u => ⟨seats_sit_ne _ _ u, seats_sit_ne _ _ u, chair_sit_ne _ _ u,
    update_of_ne (fun v => u ⟨(Prod.mk.inj v).2, (Prod.mk.inj v).1⟩) ..⟩) (seats_sit ..) (seats_sit ..) ?_ B.board B.joins rfl rfl B.coins
    (by rw [B.lam]) B.fit B.lists B.keys B.key B.pair mk rfl rfl rfl (fun _ => (B.tossed' (p := p) la mk e₁ (fun _ => rfl) two.ge :))
    fun v => absurd v (by show ¬ 4 ≤ 3; decide)) m₄
  exact { z with
    step := rfl, seed := rfl, lam := rfl, trip := et
    free := fun v => absurd v (by show ¬ 3 < 3; decide)
    empty := fun v => absurd v (by show ¬ 3 = 0; decide)
    chair := fun _ => ⟨_, chair_sit .., { f with step := rfl, seed := rfl, share := fun v => absurd v (by show ¬ 5 ≤ 3; decide) }⟩
    first := fun _ => z.first one
    fifth := fun v => absurd v (by show ¬ 5 ≤ 3; decide)
    lines := fun _ => z.lines two.ge
    seeded := fun _ l hl j hj => outs l (by simp [onSet, show l ∈ p.set from hl]) j (by
      rw [sizeOf', ec₀, Option.map_some, ← size₀] at sz; exact Option.some.inj sz ▸ hj)
    commits := fun v => absurd v (by show ¬ 3 = 6; decide) }
end Glaze.Game.Quantum.Pool
