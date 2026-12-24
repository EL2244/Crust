import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeOpened
/-! # The cells that each step of a batch writes -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys}
variable {m m' : Mem} {A B : ℕ → Prop}

/-- Only the points of wires in A change, and no public vector. -/
def Writes (A : ℕ → Prop) (m m' : Mem) : Prop := (∀ w, ¬ A w → m'.points w = m.points w) ∧ m'.publics = m.publics
theorem Writes.refl : Writes A m m := ⟨fun _ _ => rfl, rfl⟩
theorem Writes.trans {a b c : Mem} (h : Writes A a b) (g : Writes A b c) : Writes A a c :=
  ⟨fun w n => (g.1 w n).trans (h.1 w n), g.2.trans h.2⟩
theorem Writes.mono (h : Writes A m m') (s : ∀ w, A w → B w) : Writes B m m' := ⟨fun w n => h.1 w fun a => n (s w a), h.2⟩
theorem form_writes (y : Party) : Writes (· ∈ y.waiting[y.done]!) y.mem y.form.mem ∧ ∀ r : ℕ, ∀ w ∈ y.form.waiting[r]!, w ∈ y.waiting[r]! := by
  have := List.foldlRecOn (motive := fun a : Mem × List ℕ => Writes (· ∈ y.waiting[y.done]!) y.mem a.1 ∧ ∀ w ∈ a.2, w ∈ y.waiting[y.done]!)
    y.waiting[y.done]! (fun a w => if Formable y.plan a.1 w y.me then (formed y.plan a.1 w y.me, a.2) else (a.1, a.2 ++ [w]))
    (b := (y.mem, [])) ⟨.refl, nofun⟩ fun a h w hw => by
      split
      · refine ⟨h.1.trans ?_, h.2⟩
        unfold formed; dsimp only
        split <;> exact ⟨fun u n => update_of_ne (fun e : u = w => n (by rw [e]; exact hw)) .., rfl⟩
      · exact ⟨h.1, fun u m => (List.mem_append.1 m).elim (h.2 u) fun m => List.mem_singleton.1 m ▸ hw⟩
  refine ⟨this.1, fun r w hw => ?_⟩
  simp only [Party.form, bang_set] at hw
  split at hw
  · next e => exact e.1 ▸ this.2 w hw
  · exact hw
theorem dealt_points {me f} (h : ∀ m d, (f m d).points = m.points) (m : Mem) : (asDealer P me f m).points = m.points :=
  List.foldlRecOn (motive := fun a : Mem => a.points = m.points) _ _ rfl fun a e d _ => (h a d).trans e
/-- The wires that the link gives after round after + 4. -/
def Late (P : Plan) (w : ℕ) : Prop := ∃ d ∈ dealers P, w = d.left.val ∨ w = d.right.val ∨ w = d.claims.val ∨ w = d.last.val
theorem link_writes {y : Party} {a} (e : y.linkStep = .ok a) : Writes (fun w => AtLink y.plan 4 y.done ∧ Late y.plan w) y.mem a.2.mem := by
  refine ⟨fun w n => ?_, link_publics e⟩
  unfold Party.linkStep at e
  split at e
  · cases e; rfl
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2
    split
    · rename_i z _ _ _ m q
      unfold linkSums at q
      split at q <;> cases q
      exact congrFun (dealt_points (f := enterK y.plan z) (fun m d => List.foldlRecOn (motive := fun a : Mem => a.points = m.points) _ _ rfl
        fun _ e _ _ => e) _) w
    · rfl
  split at e
  · obtain ⟨b, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    exact congrFun (dealt_points (f := enterList _ _ _ _) (fun _ _ => rfl) _) w
  split at e
  · next t =>
    obtain rfl := halts_pure.1 (need_bind.1 e).2
    simp only [linkRows]
    rename_i z _ _ _
    cases z.coin with
    | none => rfl
    | some c =>
      have ne : ∀ d ∈ dealers y.plan, w ≠ d.left.val ∧ w ≠ d.right.val ∧ w ≠ d.claims.val ∧ w ≠ d.last.val := fun d hd => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> exact fun e => n ⟨t, d, hd, by simp [e]⟩
      refine List.foldlRecOn (motive := fun v : ℕ → Vec => v w = y.mem.points w) _ _ (List.foldlRecOn (motive := fun v : ℕ → Vec =>
        v w = y.mem.points w) _ _ rfl fun v h d hd => ?_) fun v h d hd => (update_of_ne (ne d hd).2.2.2 ..).trans h
      simp only [firstLine, update_of_ne (ne d hd).1, update_of_ne (ne d hd).2.1, update_of_ne (ne d hd).2.2.1, h]
  · cases e; rfl
/-- The wires that the steps before a message write. -/
def Fresh (y : Party) (w : ℕ) : Prop := w ∈ y.waiting[y.done]! ∨ AtLink y.plan 4 y.done ∧ Late y.plan w
theorem engine_writes {y z : Party} (C : Core y) (e : y.prepare = .ok (.ok (), z)) :
    Writes (Fresh y) y.mem z.mem ∧ ∀ r : ℕ, ∀ w ∈ z.waiting[r]!, w ∈ y.waiting[r]! := by
  obtain ⟨-, p, -, cl, co⟩ := C
  obtain ⟨f1, f2⟩ := form_writes y
  unfold Party.prepare at e
  split at e
  · cases halts_pure.1 e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_pos (by exact p)] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  have l := link_writes e1
  have keep : a.2.waiting = y.form.waiting ∧ a.2.coins = none := by
    unfold Party.linkStep at e1
    split at e1
    · cases e1; exact ⟨rfl, co⟩
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; split <;> exact ⟨rfl, co⟩
    split at e1
    · obtain ⟨b, -, e1⟩ := draws_bind.1 (need_bind.1 e1).2; obtain rfl := halts_pure.1 e1; exact ⟨rfl, co⟩
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; exact ⟨rfl, co⟩
    · cases e1; exact ⟨rfl, co⟩
  split at e
  · next n => cases halts_pure.1 e; exact absurd rfl n
  split at e
  · cases halts_pure.1 e
  rw [show a.2.weighRows = pure a.2 by simp only [Party.weighRows, keep.2], ite_self] at e
  obtain ⟨u, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e2
  cases halts_pure.1 (need_bind.1 e).2
  exact ⟨(f1.mono fun _ => .inl).trans ⟨fun w n => l.1 w fun t => n (.inr t), l.2⟩, fun r w hw => f2 r w (keep.1 ▸ hw)⟩
theorem engine_weights {y z : Party} (C : Core y) (e : y.prepare = .ok (.ok (), z)) : z.link.map (·.weights) = y.link.map (·.weights) := by
  obtain ⟨-, p, -, cl, co⟩ := C
  unfold Party.prepare at e
  split at e
  · cases halts_pure.1 e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_pos (by exact p)] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  have keep : a.2.link.map (·.weights) = y.link.map (·.weights) ∧ a.2.coins = none := by
    unfold Party.linkStep at e1
    split at e1
    · cases e1; exact ⟨rfl, co⟩
    rename_i z hz
    replace hz : y.link = some z := hz
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; split <;> exact ⟨rfl, co⟩
    split at e1
    · obtain ⟨b, q, e1⟩ := draws_bind.1 (need_bind.1 e1).2
      obtain rfl := halts_pure.1 e1
      simp only [linkProve] at q
      split at q <;> cases q
      exact ⟨by rw [hz]; rfl, co⟩
    split at e1
    · obtain rfl := halts_pure.1 (need_bind.1 e1).2; exact ⟨by rw [hz]; rfl, co⟩
    · cases e1; exact ⟨rfl, co⟩
  split at e
  · next n => cases halts_pure.1 e; exact absurd rfl n
  split at e
  · cases halts_pure.1 e
  rw [show a.2.weighRows = pure a.2 by simp only [Party.weighRows, keep.2], ite_self] at e
  obtain ⟨u, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e2
  cases halts_pure.1 (need_bind.1 e).2
  exact keep.1
theorem handIn_writes {u} (e : x.handIn m u = .ok m') : m'.points = m.points ∧ m'.publics = m.publics := by
  unfold Member.handIn at e
  have last {m m' : Mem} {l : List program.firm.Last} {f : Mem → program.firm.Last → Halts Mem}
      (hf : ∀ m a c, f m a = .ok c → c.points = m.points ∧ c.publics = m.publics) (e : l.foldlM f m = .ok m') :
      m'.points = m.points ∧ m'.publics = m.publics := ok_loop l f (fun _ c => c.points = m.points ∧ c.publics = m.publics) m ⟨rfl, rfl⟩
    (fun _ _ _ _ _ _ g e => ⟨(hf _ _ _ e).1.trans g.1, (hf _ _ _ e).2.trans g.2⟩) e
  have one (m : Mem) (a : program.firm.Last) (c) {p : Prop} [Decidable p] {q v} (e : (if p then need q >>= fun _ => pure
      { m with handed := v } else pure m : Halts Mem) = .ok c) : c.points = m.points ∧ c.publics = m.publics := by
    split at e
    · obtain rfl := halts_pure.1 (need_bind.1 e).2; exact ⟨rfl, rfl⟩
    · obtain rfl := halts_pure.1 e; exact ⟨rfl, rfl⟩
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e
  · obtain ⟨_, q, e⟩ := halts_bind.1 (need_bind.1 e).2
    cases halts_pure.1 q
    have := last (fun m a c e => one m a c e) e
    exact this
  · obtain ⟨_, q, e⟩ := halts_bind.1 e
    cases halts_pure.1 q
    exact last (fun m a c e => one m a c e) e
theorem prepare_writes (C : Core x.toParty) (T : AllTyped x.plan x.works) (A : At x x.done x.done) {z} (e : x.prepare = .ok (.ok (), z)) :
    Writes (Fresh x.toParty) x.mem z.mem ∧ ∀ r : ℕ, ∀ w ∈ z.waiting[r]!, w ∈ x.waiting[r]! := by
  unfold Member.prepare at e
  obtain ⟨⟨r, y⟩, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, w, o, st, rfl, -⟩ := (engine_fine C fun _ => ⟨A.mems, A.waits, A.links⟩).2 _ e1
  dsimp only at e
  split at e
  · rename_i n; cases halts_pure.1 e; exact absurd rfl n
  rename_i n
  obtain rfl := not_not.1 n
  obtain ⟨g, s⟩ := engine_writes C e1
  obtain ⟨y, e2, e⟩ := halts_bind.1 e
  obtain ⟨⟨l, rfl, -⟩, -⟩ := weighs_ok (x := { x with mem := m, waiting := w, link := o, stage := st }) T e2
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  have := ok_loop _ _ (fun _ c => c.points = m.points ∧ c.publics = m.publics) m ⟨rfl, rfl⟩
    (fun _ _ _ _ _ _ g e => ⟨(handIn_writes e).1.trans g.1, (handIn_writes e).2.trans g.2⟩) e3
  exact ⟨g.trans ⟨fun w _ => congrFun this.1 w, this.2⟩, s⟩
theorem tail_writes (b : x.plan.run = false) {r w a} (e : x.tail aes k r w = .ok a) :
    Writes (fun w => (commitIn x.plan r).isSome ∧ DrawnFrom x.plan w .Blind) x.mem a.2.mem := by
  unfold Member.tail at e
  obtain ⟨⟨s, y⟩, e1, e⟩ := halts_bind.1 e
  have : Writes (fun w => (commitIn x.plan r).isSome ∧ DrawnFrom x.plan w .Blind) x.mem y.mem := by
    cases q : commitIn x.plan r with
    | none => rw [q] at e1; cases halts_pure.1 e1; exact .refl
    | some c =>
      rw [q] at e1
      obtain ⟨z, e2, e1⟩ := halts_bind.1 e1
      unfold Member.sums at e2
      cases halts_pure.1 (need_bind.1 e2).2
      cases halts_pure.1 e1
      simp only [Member.commit, b, Bool.false_eq_true, if_false]
      refine ⟨fun w n => ?_, rfl⟩
      simp only [Batch.drawn, drawnOn]
      split
      · next G i t => exact if_neg fun u => n ⟨rfl, G, i, .inl t, u⟩
      · next G i t => exact if_neg fun u => n ⟨rfl, G, i, .inr t, u⟩
      · rfl
  cases halts_pure.1 e
  split
  · obtain ⟨t', e'⟩ := reveal_keeps y
    dsimp only; rw [e']; exact this
  · exact this
/-- A message of a round: the steps before it give z, whose memory the vectors read. -/
theorem round_writes (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (T : AllTyped x.plan x.works) {out}
    (e : x.round aes k = .ok (.ok out, y)) : Writes (fun w => Fresh x.toParty w ∨ (commitIn x.plan (x.done + 1)).isSome ∧ DrawnFrom x.plan w .Blind)
      x.mem y.mem ∧ ∀ r : ℕ, ∀ w ∈ y.waiting[r]!, w ∈ x.waiting[r]! := by
  obtain ⟨s, -⟩ := round_ok G n b T e
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1 s
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rw [if_neg (by simp [s])] at e
  obtain ⟨⟨r, z⟩, e1, e⟩ := halts_bind.1 e
  cases r with
  | error _ => cases halts_pure.1 e
  | ok u =>
  obtain ⟨g1, w1⟩ := prepare_writes G.1 T A e1
  obtain ⟨m, w, o, st, l, rfl, -⟩ := prepare_ok G.1 A T e1
  obtain ⟨⟨r, z⟩, e2, e⟩ := halts_bind.1 e
  have g2 : z.mem.points = m.points ∧ z.mem.publics = m.publics := by
    unfold Member.vectors at e2
    replace e2 := (need_bind.1 e2).2
    dsimp only at e2
    split at e2 <;> cases halts_pure.1 e2 <;> exact ⟨rfl, rfl⟩
  obtain ⟨m2, ls, rfl, -⟩ := vectors_ok e2
  cases r with
  | error _ => cases halts_pure.1 e
  | ok v =>
  obtain ⟨⟨r, z⟩, e3, e⟩ := halts_bind.1 e
  have g3 := tail_writes (by exact b) e3
  obtain ⟨m3, l3, t, rfl, -⟩ := tail_ok e3
  cases r with
  | error _ => cases halts_pure.1 e
  | ok rest =>
  have e := halts_pure.1 e
  rw [if_neg fun c => (batch_of G.1.1 b).alone.1 c.2] at e
  cases e
  exact ⟨((g1.mono fun _ => .inl).trans ⟨fun w _ => congrFun g2.1 w, g2.2⟩).trans (g3.mono fun _ => .inr), w1⟩

end Refine.SeedEngineFirm.Proof.Bridge
