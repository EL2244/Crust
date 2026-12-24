import LargeTables.Witness.Honest.Won
import LargeTables.Proof.Many.Quiet

/-! # The game of many runs can be won, and its gates on requests hold -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {N n : ℕ} {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F Q A Z β B} {ν : Shares → PMF Pair}
  {h : (z : Q) → τ → PMF (A z × τ)} {H : Bytes → Out} {g : (z : Wire.Table F.rings) → z.Val} {k : (z : F.Table) → z.Val} {key : KeyOnly.Key} {r : Fin n}

/-- A player of one run, as a player of run r. -/
def inRun (r : Fin n) {α : Type} (P : F.Player Z β B α) : F.Players n Z β B α := let ask := call (R := Two (fun _ => Out) fun x : Fin n × F.Turn Z => x.2.Reply β B)
  P.via fun | .inl z => ask (.inl z) | .inr x => ask (.inr (r, x))
variable (g k) in
def tagged : (z : F.Tagged n) → z.Val | .inl z => k z.2 | .inr z => g z.2
variable (H g k) in
def fixOn {α : Type} (m : F.Codes n Q A α) : Prog Q A α := (m.via (answered (tagged g k))).via (answered (V' := fun _ => Out) H)
theorem fix_tag {α : Type} (x : F.Code Q A α) : fixOn H g k (Frame.tag r x) = plainOn H g k x := by
  rw [fixOn, Frame.tag, via_via, via_via, plainOn]; congr 1; funext z
  rcases z with ((z | z) | (_ | _)) | z <;> simp only [answered, via_call, via_pure, tagged]
theorem fix_map {α γ : Type} (x : F.Codes n Q A α) (f : α → γ) : fixOn H g k (f <$> x) = f <$> fixOn H g k x := by simp only [fixOn, via_map]
variable (H g k C' N E h key ν r) in
/-- One move in run r, on the memory of all runs. -/
def manyOn : (x : Bytes ⊕ F.Turn Z) → F.Homes n × τ → PMF (Two (fun _ => Out) (Turn.Reply β B) x × F.Homes n × τ) := under h fun
  | .inl z, S => pure (H z, S)
  | .inr x, S => fixOn H g k (S.move (within ∅ C' N E ν key.1.2 r) r x)
/-- The memory s is that of run r, and all requests belong to this run. -/
def Mirrors (r : Fin n) (s : F.Home) (S : F.Homes n) : Prop := { S.home r with salts := S.salts } = s ∧ ∀ y, ∀ r' ∈ S.owner y, r' = r
theorem mem_many {x : F.Turn Z} {S : F.Homes n} {u : τ} {a S' u'} (e : ((a, S'), u') ∈ (lawWith h (fixOn H g k (S.move (within ∅ C' N E ν key.1.2 r) r x)) u).support) :
    (a, S', u') ∈ (lawWith (manyOn C' N E ν h H g k key r) (turned β B x) (S, u)).support := by
  rw [turned, lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, e, rfl⟩
/-- The move itself, with the memory written back. -/
theorem mem_go {x : F.Turn Z} {s S u z} (m : Mirrors r s S) (hz : z ∈ (lawWith (stepOn H g k C' N E h false key ν) (turned β B x) (s, u)).support) {γ : Type}
    (f : x.Reply β B × F.Home → γ) : (f (z.1, z.2.1), z.2.2) ∈
      (lawWith h (fixOn H g k (f <$> within ∅ C' N E ν key.1.2 r x { S.home r with salts := S.salts })) u).support := by
  rw [fix_map, within, fix_tag, m.1]; exact mem_lawWith_map.2 ⟨_, mem_turned.1 hz, rfl⟩
theorem Mirrors.next {s S} (m : Mirrors r s S) (s' : F.Home) (R) : Mirrors r s' { S with home := update S.home r s', salts := s'.salts, ready := R } :=
  ⟨by simp only [update_self], m.2⟩

/-- The moves beside draws keep the count of salts. -/
def Still : F.Turn Z → Prop | .start .. | .collect .. | .take .. | .matrix | .engine _ | .move _ => True | _ => False
theorem keeps_salts {x : F.Turn Z} (hx : Still x) (s : F.Home) (M own last) : Leaves (·.2.salts = s.salts) (turn ∅ C' N E none M own last ν x s) := by
  have list (s' : F.Home) (e : s'.salts = s.salts) (j l a b y) : Leaves (·.2.salts = s.salts) (s'.list ∅ j l a b y : F.Code Q A _) := Many.leaves_bind _ fun _ => e
  cases x with
  | start j y =>
    simp only [turn]; split
    · split_ifs
      all_goals first | rfl | exact Many.leaves_bind _ fun _ => Many.leaves_bind _ fun b => show Home.salts (ite ..) = _ by split_ifs <;> rfl
    · rfl
  | collect j m =>
    simp only [turn]; cases s.runs j m
    · rfl
    · refine Many.leaves_bind _ fun a => ?_
      split
      exacts [list s rfl .., Many.leaves_bind _ fun _ => list s rfl .., rfl, rfl]
  | take j a y =>
    simp only [turn]; split
    · refine Many.leaves_bind _ fun t => ?_
      split_ifs <;> first | rfl | (apply list; rfl)
    · rfl
  | matrix => rfl
  | engine z => exact Many.leaves_map _ fun _ => rfl
  | move x =>
    rcases x with _ | _ | _ | _ | x
    case late => cases x <;> exact Many.leaves_map _ fun _ => rfl
    all_goals exact Many.leaves_map _ fun _ => rfl
  | _ => exact hx.elim
theorem still_salts {x : F.Turn Z} (hx : Still x) {s u z} (hz : z ∈ (lawWith (stepOn H g k C' N E h false key ν) (turned β B x) (s, u)).support) :
    z.2.1.salts = s.salts := lawWith_leaves (Many.leaves_via _ (keeps_salts hx s ..)) _ _ (mem_turned.1 hz)

variable (H g k C' N E h key ν r) in
/-- Each path of the player keeps the count of salts, and is a path in run r. -/
def Lifts {α : Type} (m : F.Player Z β B α) : Prop := ∀ s u, ∀ z ∈ (lawWith (stepOn H g k C' N E h false key ν) m (s, u)).support, z.2.1.salts = s.salts ∧
  ∀ S, Mirrors r s S → ∃ S', (z.1, S', z.2.2) ∈ (lawWith (manyOn C' N E ν h H g k key r) m (S, u)).support ∧ Mirrors r z.2.1 S'
theorem lifts_pure {α : Type} (a : α) : Lifts C' N E ν h H g k key r (pure a : F.Player Z β B α) := fun s u z hz => by
  obtain rfl := mem_lawWith_pure.1 hz; exact ⟨rfl, fun S m => ⟨S, mem_lawWith_pure.2 rfl, m⟩⟩
theorem lifts_bind {α γ : Type} {x : F.Player Z β B α} {f : α → F.Player Z β B γ} (a : Lifts C' N E ν h H g k key r x) (b : ∀ y, Lifts C' N E ν h H g k key r (f y)) :
    Lifts C' N E ν h H g k key r (x >>= f) := fun s u z hz => by
  obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
  refine ⟨(b y.1 y.2.1 y.2.2 z hz).1.trans (a s u y hy).1, fun S m => ?_⟩
  obtain ⟨S₁, c, m⟩ := (a s u y hy).2 S m
  obtain ⟨S₂, d, m⟩ := (b y.1 y.2.1 y.2.2 z hz).2 S₁ m
  exact ⟨S₂, mem_lawWith_seq.2 ⟨_, c, d⟩, m⟩
theorem lifts_turn {x : F.Turn Z} (hx : Still x) (ns : ∀ j y, x ≠ .start j y) : Lifts C' N E ν h H g k key r (turned β B x) := fun s u z hz =>
  ⟨still_salts hx hz, fun S m => ⟨_, mem_many (by
    have := mem_go m hz fun o => (o.1, { S with home := update S.home r o.2, salts := o.2.salts })
    cases x <;> first | exact hx.elim | exact absurd rfl (ns _ _) | exact this), m.next _ S.ready⟩⟩
theorem lifts_every {γ : Type} [Inhabited γ] {f : p.Party → F.Player Z β B γ} (a : ∀ j, Lifts C' N E ν h H g k key r (f j)) : Lifts C' N E ν h H g k key r (every f) := by
  unfold every
  generalize (default : p.Party → γ) = y
  induction (univ : Finset p.Party).toList generalizing y with
  | nil => exact lifts_pure _
  | cons j l ih => rw [List.foldlM_cons, map_eq_pure_bind]; exact lifts_bind (lifts_bind (a j) fun _ => lifts_pure _) ih
theorem lifts_engine {α : Type} (m : Prog Z B α) : Lifts C' N E ν h H g k key r (m.via fun z => turned β B (.engine z)) := by
  induction m with
  | ret a => exact lifts_pure a
  | draw q f ih =>
    intro s u z hz
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    exact ⟨(ih b s u z hz).1, fun S m => ((ih b s u z hz).2 S m).imp fun _ c => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.1⟩, c.2⟩⟩
  | ask z f ih => exact lifts_bind (lifts_turn trivial nofun) ih
theorem lifts_list (m) : Lifts C' N E ν h H g k key r (listOn β B m) := lifts_every fun _ => lifts_turn trivial nofun

/-- A batch adds one salt at most for each holder. If it adds one for each, the holders are ready at their starts, and its path is a path in run r. -/
theorem batch_many (K : Clerk F Z β B) (o : F.Order) (m : ℕ) {s u z} (hz : z ∈ (lawWith (stepOn H g k C' N E h false key ν) (batchOn K o m) (s, u)).support) :
    (∀ j, z.2.1.salts j ≤ s.salts j + 1) ∧ ((∀ j, z.2.1.salts j = s.salts j + 1) → ∀ S, Mirrors r s S →
      ∃ S', (z.1, S', z.2.2) ∈ (lawWith (manyOn C' N E ν h H g k key r) (batchOn K o m) (S, u)).support ∧ Mirrors r z.2.1 S') := by
  obtain ⟨a, ha, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨b, hb, hz⟩ := mem_lawWith_seq.1 hz
  have rest := lifts_bind (r := r) (lifts_engine _) (fun _ => lifts_bind (lifts_every fun j => lifts_turn (x := .collect j m) trivial nofun) fun _ => lifts_pure _) b.2.1 b.2.2 z hz
  have kept : b.2.1.salts = a.2.1.salts := by
    obtain ⟨_, -, -, c⟩ := every_sim (h' := stepOn H g k C' N E h false key ν) (good := fun _ => True) (Rel := fun _ v v' => v' = v ∧ v.1.salts = a.2.1.salts)
      (fun D j v v' _ e x hx _ => ⟨x, e.1 ▸ hx, rfl, rfl, (still_salts (x := .start j _) trivial (s := v.1) (u := v.2) hx).trans e.2⟩) ⟨rfl, rfl⟩ b hb fun _ => trivial
    exact c.2
  have draws (S) (m : Mirrors r s S) : ∃ a' ∈ (lawWith (manyOn C' N E ν h H g k key r) (every fun j => turned β B (.draw j)) (S, u)).support, a'.1 = a.1 ∧
      a'.2.2 = a.2.2 ∧ Mirrors r a.2.1 a'.2.1 ∧ ∀ j, a.2.1.salts j ≤ s.salts j + 1 ∧ (a.2.1.salts j = s.salts j + 1 → j ∈ a'.2.1.ready) := by
    obtain ⟨a', ha', e, c⟩ := every_sim (h' := manyOn C' N E ν h H g k key r) (f' := fun j => turned β B (.draw j)) (good := fun _ => True)
      (Rel := fun D (v : F.Home × τ) (v' : F.Homes n × τ) => v'.2 = v.2 ∧ Mirrors r v.1 v'.1 ∧ ∀ j,
        v.1.salts j ≤ s.salts j + 1 ∧ (v.1.salts j = s.salts j + 1 → j ∈ v'.1.ready) ∧ (j ∉ D → v.1.salts j = s.salts j))
      (fun D j v v' hj e x hx _ => by
        obtain ⟨S, _⟩ := v'; obtain ⟨t, w⟩ := v; obtain ⟨rfl, m, e⟩ := e
        have one := mem_go m hx fun o => (o.1, if o.1.isSome then { S with home := update S.home r o.2, salts := o.2.salts, ready := insert j S.ready }
          else { S with home := update S.home r o.2, salts := o.2.salts })
        have two := mem_turned.1 hx
        simp only [turn, plain_map, plain_port] at two
        obtain ⟨y, -, ey⟩ := mem_lawWith_map.1 two
        obtain ⟨⟨e₁, e₂⟩, -⟩ : (y.1 = x.1 ∧ (if y.1.isSome then { t with salts := update t.salts j (t.salts j + 1) } else t) = x.2.1) ∧ y.2 = x.2.2 := by
          simpa only [Prod.mk.injEq] using ey
        refine ⟨(x.1, _, x.2.2), mem_many (by simpa only [Homes.move, Functor.map_map] using one), rfl, rfl, by split_ifs <;> exact m.next _ _, fun l => ?_⟩
        have ej : t.salts j = s.salts j := (e j).2.2 hj
        have el : t.salts l ≤ s.salts l + 1 ∧ (t.salts l = s.salts l + 1 → l ∈ S.ready) ∧ (l ∉ D → t.salts l = s.salts l) := e l
        rw [← e₂, e₁]
        by_cases c : l = j
        · subst c; split_ifs <;> simp [ej]
        · split_ifs
          · simp only [update_of_ne c]
            exact ⟨el.1, fun x => Set.mem_insert_of_mem _ (el.2.1 x), fun x => el.2.2 fun y => x (by simp [y])⟩
          · exact ⟨el.1, el.2.1, fun x => el.2.2 fun y => x (by simp [y])⟩)
      (u' := (S, u)) ⟨rfl, m, fun _ => by simp⟩ a ha fun _ => trivial
    exact ⟨a', ha', e, c.1, c.2.1, fun j => ⟨(c.2.2 j).1, (c.2.2 j).2.1⟩⟩
  refine ⟨fun j => ?_, fun all S m => ?_⟩
  · rw [rest.1, kept]
    exact ((draws { home := fun _ => s, salts := s.salts } ⟨rfl, nofun⟩).choose_spec.2.2.2.2 j).1
  obtain ⟨a', ha', e₁, e₂, m, rd⟩ := draws S m
  obtain ⟨b', hb', e₃, e₄, m, -⟩ := every_sim (h' := manyOn C' N E ν h H g k key r)
    (f' := fun j => turned β B (.start j (o, fun l => (a.1 l).getD (Classical.arbitrary _)))) (good := fun _ => True)
    (Rel := fun D (v : F.Home × τ) (v' : F.Homes n × τ) => v'.2 = v.2 ∧ Mirrors r v.1 v'.1 ∧ ∀ j ∉ D, j ∈ v'.1.ready)
    (fun D j v v' hj e x hx _ => by
      obtain ⟨S, _⟩ := v'; obtain ⟨t, w⟩ := v; obtain ⟨rfl, m, e⟩ := e
      have one := mem_go m hx fun o' => (o'.1, { S with
        home := update S.home r o'.2, salts := o'.2.salts, ready := S.ready \ {j}
        owner := if o'.1.isSome then update S.owner (o, fun l => (a.1 l).getD (Classical.arbitrary _)) (some r) else S.owner })
      refine ⟨(x.1, _, x.2.2), mem_many (by simpa only [Homes.move, if_pos (And.intro (e j hj) (m.2 _)), Functor.map_map] using one), rfl, rfl,
        ⟨by simp only [update_self], fun y r' hr => ?_⟩, fun l hl => ?_⟩
      on_goal 2 => exact (⟨e l fun c => hl (by simp [c]), fun c => hl (by simp [show l = j from c])⟩ : l ∈ S.ready \ {j})
      dsimp only at hr
      split_ifs at hr
      · by_cases c : y = (o, fun l => (a.1 l).getD (Classical.arbitrary _))
        · subst c; simpa [eq_comm] using hr
        · exact m.2 y r' (by simpa only [update_of_ne c] using hr)
      · exact m.2 y r' hr)
    (u' := a'.2) ⟨e₂, m, fun j _ => (rd j).2 (by rw [← kept, ← rest.1, all])⟩ b hb fun _ => trivial
  obtain ⟨S', c, m⟩ := rest.2 b'.2.1 m
  exact ⟨S', mem_lawWith_seq.2 ⟨a', ha', mem_lawWith_seq.2 ⟨b', e₁ ▸ hb', by rw [e₃, show b'.2 = (b'.2.1, b.2.2) from Prod.ext rfl e₄]; exact c⟩⟩, m⟩
/-- A key generation that ends with two salts at each holder is a path in run r. -/
theorem key_many (K : Clerk F Z β B) {u z} (hz : z ∈ (lawWith (stepOn H g k C' N E h false key ν) (keyOn K) ({}, u)).support) (two : ∀ j, z.2.1.salts j = 2) :
    ∃ S', (z.1, S', z.2.2) ∈ (lawWith (manyOn C' N E ν h H g k key r) (keyOn K) ({}, u)).support ∧ Mirrors r z.2.1 S' := by
  obtain ⟨a, ha, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨b, hb, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨c, hc, hz⟩ := mem_lawWith_seq.1 hz
  have x₁ := batch_many (r := r) K _ _ ha
  have x₂ := lifts_list (r := r) _ a.2.1 a.2.2 b hb
  have x₃ := batch_many (r := r) K _ _ (s := b.2.1) (u := b.2.2) hc
  have x₄ := lifts_bind (r := r) (lifts_list _) (fun _ => lifts_bind (lifts_turn (x := .matrix) trivial nofun) fun _ => lifts_bind (lifts_list _) fun _ =>
    lifts_bind (lifts_list _) fun _ => lifts_pure _) c.2.1 c.2.2 z hz
  have e (j) : a.2.1.salts j = 0 + 1 ∧ c.2.1.salts j = b.2.1.salts j + 1 := by
    have := x₁.1 j; have := x₃.1 j; have := two j; have := congrFun x₂.1 j; have := congrFun x₄.1 j
    have : ({} : F.Home).salts j = 0 := rfl
    omega
  obtain ⟨S₁, p₁, m⟩ := x₁.2 (fun j => (e j).1) {} ⟨rfl, nofun⟩
  obtain ⟨S₂, p₂, m⟩ := x₂.2 S₁ m
  obtain ⟨S₃, p₃, m⟩ := x₃.2 (fun j => (e j).2) S₂ m
  obtain ⟨S₄, p₄, m⟩ := x₄.2 S₃ m
  exact ⟨S₄, mem_lawWith_seq.2 ⟨_, p₁, mem_lawWith_seq.2 ⟨_, p₂, mem_lawWith_seq.2 ⟨_, p₃, p₄⟩⟩⟩, m⟩

/-- The forger of one run wins the game of many runs in run r, behind any world. -/
theorem robs_many {X : F.Rules} {K : Clerk F Z β B} {allowed} (W : World X C' E K allowed) (S : Setup F X ∅ C') (a₀ : allowed 0) (a₁ : allowed 1)
    (ne : W.last 1 ≠ W.last 0) (r : Fin n) :
    ∃ aid u, (True, u) ∈ (lawWith W.h (closed (playAll ∅ C' N E ν ((r, ·) <$> inRun r (robber K)))) (W.first aid)).support := by
  obtain ⟨key, -, f⟩ := exists_fine
  let g (z : Wire.Table F.rings) : z.Val := z.law.support_nonempty.some
  let k (z : F.Table) : z.Val := z.law.support_nonempty.some
  obtain ⟨aid, i, hi, z, hz, e, x, t, mem, c⟩ := key_path (N := N) (ν := ν) W S a₀ a₁ ne 0 g k f
  obtain ⟨S₀, p₀, m₀⟩ := (lifts_engine (r := r) _ _ _ _ (engine_lifts (H := 0) (g := g) (k := k) (C' := C') (N := N) (dealer := false) (key := key) (ν := ν) _ {} _ i hi)).2
    {} ⟨rfl, nofun⟩
  obtain ⟨S₁, p₁, m₁⟩ := key_many (r := r) K hz fun j => (c.stage.1 j).2
  obtain rfl : S₀ = {} := by
    refine lawWith_inv (h := fun z => manyOn C' N E ν W.h 0 g k key r (.inr (.engine z))) (Inv := fun s => s.1 = {}) (fun y s hs o ho => ?_) K.init (s := ({}, W.first aid)) rfl
      (i.1, S₀, i.2) (by rw [lawWith_via] at p₀; simpa only [turned, lawWith_call] using p₀)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    simp only [Homes.move, hs, fix_map, within, fix_tag, turn, plain_map, Functor.map_map] at hw
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw
    simp
  have path : (([], stolen 0 key.pub), S₁, z.2.2) ∈ (lawWith (manyOn C' N E ν W.h 0 g k key r) (robber K) ({}, W.first aid)).support :=
    mem_lawWith_seq.2 ⟨_, p₀, mem_lawWith_seq.2 ⟨_, p₁, by
      rw [e]; exact steal_point (fun y => by simp only [manyOn, under, lawWith_pure, PMF.pure_map]) _⟩⟩
  refine ⟨aid, z.2.2, mem_aside (g := 0) (fun _ => mem_unif _) _ ?_⟩
  rw [playAll, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨fun _ => key.1.2, mem_unif _, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨(((r, [], stolen 0 key.pub), S₁), z.2.2), ?_, ?_⟩
  · rw [lawWith_via]
    refine mem_aside (g := tagged g k) (fun y => by cases y; exacts [table_full (k := k) _, wire_full (g := g) _]) _ ?_
    rw [← lawWith_via, via_serve, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨((r, [], stolen 0 key.pub), S₁, z.2.2), mem_lawWith_map.2 ⟨(([], stolen 0 key.pub), S₁, z.2.2), ?_, rfl⟩, rfl⟩
    rw [inRun, lawWith_via]
    convert path using 3
    funext y s
    cases y
    · simp only [lawWith_call, manyOn, under, via_map, via_call, answered, map_pure]
    · simp only [lawWith_call]; rfl
  have v := stolen_valid 0 f
  have d : (S₁.home r).desk = z.2.1.desk := by rw [← m₁.1]
  simp only [MoulinCores.Valid, accepts, verify_fixed, pure_bind] at v
  simp only [d, c.desk, Option.elim_some, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true (.inl ⟨of_eq_true (Prog.ret.inj v), List.not_mem_nil⟩)).symm)

/-- **The game of many runs can be won in each run,** on the messages of the engine and beside its functionality. -/
theorem many_won (X : F.Rules) (Q : ℕ) (ν : Shares → PMF Pair) (fix) (S : Setup F X ∅ C') (z : F.Sized) (m : Mended X fix) (r : Fin n) :
    0 < allOnMessages ∅ C' Q X ν ((r, ·) <$> inRun r (robber (mailClerk X C' fix))) ∧ 0 < allOnRuns ∅ C' Q X ν ((r, ·) <$> inRun r (robber (runClerk F))) := by
  obtain ⟨W, ne, -, pos⟩ := partReal p F X C' fix S z m
  obtain ⟨W', ne', pos'⟩ := partRuns p F X C' S z
  obtain ⟨aid, u, h⟩ := robs_many (N := Q) (ν := ν) W S trivial trivial (ne 1 (by decide)) r
  obtain ⟨aid', u', h'⟩ := robs_many (N := Q) (ν := ν) W' S (by decide) (by decide) ne' r
  exact ⟨pos aid _ u h, pos' aid' _ u' h'⟩
/-- **At each row of the specification, on pair keys,** in both forms and under the chains, the game of one generated key and the game of many runs can be won. -/
theorem won_at_size (z : Size) (hz : z ∈ rows) (chain : Bool) :
    ∃ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains), p.chain = chain ∧ AtSize z F X d ∧ ∀ C' : Finset p.Party, #C' = z.f → ∀ Q,
    (∃ P, 0 < onMessages ∅ C' Q X false (drawn d) P) ∧ ∀ n (r : Fin n), ∃ P : F.Forger, 0 < allOnMessages ∅ C' Q X (drawn d) ((r, ·) <$> inRun r P) := by
  obtain ⟨p, F, X, d, c, h⟩ := deployable z hz chain
  have ex (o : F.Order) : ∃ fix : F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts, ∀ P, X.program o = some P → P.Corrects fun g => fix g := by
    rcases e : X.program o with _ | P
    · exact ⟨0, nofun⟩
    · obtain ⟨fix, m⟩ := (h.pairs.2.choose_spec.2 o P e).2.2.2
      exact ⟨fix, fun _ x => Option.some.inj x ▸ m⟩
  choose fix m using ex
  refine ⟨p, F, X, d, c, h, fun C' hC Q => ?_⟩
  have J := h.setup ∅ C' (empty_subset _) (hC.trans h.holders.2.1.symm)
  exact ⟨⟨_, (generated_won X Q _ fix J h.sized m).1⟩, fun n r => ⟨_, (many_won X Q _ fix J h.sized m r).1⟩⟩
/-- **Control.** After a holder has taken a request in run r, each holder refuses it in each other run, and this holder starts nothing before a new salt. -/
theorem request_owned (S : F.Homes n) (run) (j : p.Party) (y) : Leaves (fun o => o.1.isSome → ∀ (r' : Fin n)
    (run' : (x : F.Turn Z) → F.Home → F.Codes n Q A (x.Reply β B × F.Home)),
    (r' ≠ r → ∀ l, o.2.move run' r' (.start l y) = pure (none, o.2)) ∧ ∀ y', o.2.move run' r' (.start j y') = pure (none, o.2))
    (S.move (Q := Q) (A := A) (β := β) (B := B) run r (.start j y)) := by
  simp only [Homes.move]
  split_ifs
  · refine Many.leaves_map _ fun o ho r' run' => ⟨fun ne l => if_neg fun c => ne (c.2 r (by simp [ho])).symm, fun y' => if_neg fun c => c.1.2 rfl⟩
  · nofun

end LargeTables.Witness.Honest
