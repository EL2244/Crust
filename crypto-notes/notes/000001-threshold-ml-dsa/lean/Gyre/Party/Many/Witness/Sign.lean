import Gyre.Party.Many.Witness.Batch
import Gyre.Party.Many.Witness.Opens
import Gyre.Party.Many.Witness.World
/-! # In a world with a plot a key is made, moves and signs under its new name, and the excuse decides the win -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
variable {w : Cast} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {k : Circuit.KeyDraw} {old new : Sharing} {P Q : Fin 1280 → Fq[X]} {ctx m M b : Bytes} {σ : Sig} {l : List (Move w.p)} {s : w.St} {ap : ℕ → Bytes × Bytes}

theorem not_zero {O : Oracles} (hO : Sound O) (h : ∀ V : Bytes, V.length = 64 → O.challenge V ≠ 0) :
    ∀ (P : Engine.Plan Fq) (V : Bytes), (V.length = 64 ∨ ∀ f, P ≠ .coin f) → ¬ Zero O V P
  | .sum v k, _, _ => not_zero hO h (k v) _ (.inl (hO.long.2.1 ..))
  | .coin f, V, l => fun z => z.elim (h V (l.resolve_right fun c => c f rfl)) (not_zero hO h _ _ (.inl (hO.long.2.1 ..)))
  | .echo _, _, _ | .show .., _, _ | .tell .., _, _ | .lock _, _, _ | .ask _, _, _ | .store .., _, _ | .stop, _, _ => id
theorem start_short {O x me link fresh held here c xs} (v : x.Valid O) (e : start O x me link fresh held here = some (c, xs)) :
    ∃ u : Bytes, u.length < 2 ^ 62 ∧ batchOf O x u = some c.batch := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨c', e, l, -, e'⟩ := e
  obtain rfl : c' = c := by cases l <;> simp_all
  obtain ⟨u, hu, short⟩ := lead_short e
  obtain ⟨⟨-, v1, v2, v3, -⟩, -⟩ := v
  have := Nat.mul_le_mul_right (1 + (helloHead + sigBytes)) (show x.who.T + x.who.f ≤ 256 by omega)
  exact ⟨u, by simp only [helloHead, sigBytes] at this short; omega, hu⟩
theorem Past.drive {O H E Ends dec assemble me B a i} : ∀ n c (xs : ℕ → Member), Past B a (xs i) → Past B a ((drive O H E Ends dec assemble me n c xs).2.2 i)
  | 0, _, _, h => h
  | n + 1, c, xs, h => by
    have : Past B a ((round O H E Ends dec assemble me c xs).2.2 i) := by
      rcases round_member (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) me c xs i with e | ⟨u, -, e⟩ <;> rw [e]
      exacts [h, Past.step (x := { xs i with stored := none }) h _ _]
    rw [Party.drive]; split
    · next e => rw [e] at this; exact Past.drive n _ _ this
    · exact this
theorem Counted.round {O H E Ends dec assemble me x N c i} {xs : ℕ → Member} (kind : x.kind = .sign) (hN : x.attempts ≤ N) (h : Counted x N (xs i)) :
    Counted x N ((round O H E Ends dec assemble me c xs).2.2 i) := by
  rcases round_member (O := O) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) me c xs i with e | ⟨u, -, e⟩ <;> rw [e]
  · exact h
  · rw [show ({ xs i with stored := none } : Member) = xs i by rw [← h.stored]]; exact h.step kind hN _ _
/-- In a log with at most one attempt, an entry with an attempt is the only one. -/
theorem only_one {x : Member} (h : tally x ≤ 1) {a : Bytes × ℕ} (ha : a ∈ x.log) (pos : a.2 ≠ 0) : a.2 = 1 ∧ ∀ e ∈ x.log, e ≠ a → e.2 = 0 := by
  have sum := ((List.perm_cons_erase ha).map (·.2)).sum_eq
  rw [List.map_cons, List.sum_cons] at sum
  unfold tally at h
  refine ⟨by omega, fun e he ne => ?_⟩
  have := List.single_le_sum (l := (x.log.erase a).map (·.2)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ((List.mem_erase_of_ne ne).2 he))
  omega
theorem sum_single {β : Type} {l : List β} (nd : l.Nodup) {a} (ha : a ∈ l) (f : β → ℕ) (h : ∀ y ∈ l, y ≠ a → f y = 0) : (l.map f).sum = f a := by
  rw [List.sum_map_eq_nsmul_single a f fun y ne hy => h y hy ne, List.count_eq_one_of_mem nd ha, one_smul]
attribute [local irreducible] Circuit.keyPrepare Circuit.keyFinish in
/-- The honest run of the batch ends in the signature, and each member has logged one attempt, in one batch and at one view. -/
theorem Cast.Plot.batch (h : w.Plot wide H E Ends assemble k old new P Q (formatted ctx m) σ b) (key : new.rho = old.rho ∧ new.t = old.t)
    (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) : ∃ c xs, ∃ n ≤ 23, ∃ n' ≤ 5, ∃ t w1 V,
    start w.O (w.x₃ wide old new) w.you w.link₂ Cast.fresh (fun j => some (w.taken wide old new Q j)) w.here₂ = some (c, xs) ∧
    let r := w.run₂ H E Ends assemble n c xs; let y := r.2.1.sign w.O (formatted ctx m) [] []
    let e := w.run₂ H E Ends assemble n' y.2 fun j => (r.2.2 j).approve w.O ctx m
    r.1 = .ready ∧ y.1 = true ∧ e.1 = .signature b t ∧ assemble (PK.of (new.rho, E new.rho) new.t).encode σ.ct σ.z w1 = some b ∧
    Env.closed.Pr (accepts (fun x => pure (H x)) 55 (.of (new.rho, E new.rho) new.t) (formatted ctx m) σ) = 1 ∧
    ((∀ j ∈ w.here₂, Counted (w.x₃ wide old new) 1 (r.2.2 j)) → ∀ j ∈ w.here₂, ∃ a ≠ 0, Past c.batch (V, a) (e.2.2 j)) := by
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  have hk : (Circuit.keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  obtain ⟨k₁, k₂, -, k₃⟩ := h.key
  obtain ⟨τ, r, w1, tape, ready, sg, asm⟩ := h.tape
  have hQ (j) : (Q j).natDegree ≤ (w.x₃ wide old new).who.f ∧ (Q j).eval 0 = k.material.s1 j := (k₃ j).2.2
  obtain ⟨c, xs, st, hl, run⟩ := signs (O := w.O) (H := H) (E := E) (Ends := Ends) (dec := w.dec) (assemble := assemble) (w.x₃ wide old new) w.you w.link₂
    Cast.fresh w.here₂ new _ k.material Q ctx m h.sound h.keeps rfl rfl h.committed hc hm hk (by rw [hf E k, key.1, key.2, k₁, k₂]) hQ
  obtain ⟨c', xs', st', opens⟩ := signs_opens (O := w.O) (H := H) (E := E) (Ends := Ends) (dec := w.dec) (assemble := assemble) h.sound h.keeps rfl rfl
    h.committed hc hm hQ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (st'.symm.trans st))
  replace hl : c'.batch.listed = w.here₂ := hl.trans (List.take_of_length_le h.room.2.2.2)
  obtain ⟨u, short, hu⟩ := start_short h.committed.valid st
  have nz := not_zero h.sound h.lucky _ (round w.O H E Ends w.dec assemble w.you c' xs').2.1.view (.inr (Party.Witness.not_coin
    (shape_sign H (w.x₃ wide old new) (new.rho, E new.rho) new.t k.material.s1 0 (B := 1) (by simp) (clear w.O (w.x₃ wide old new) w.link₂ Cast.fresh c'.batch)).1))
  have one := Party.Witness.ready_one (τ := clear w.O (w.x₃ wide old new) w.link₂ Cast.fresh c'.batch) (tape u _ short hu hl) ready
  obtain ⟨n, hn, a1, -, a2, a3⟩ := (run (h.headed _ hl)).resolve_left nz
  obtain ⟨n₀, b1, c₁, x₁, V, r₁, at'⟩ := opens (h.headed _ hl) nz (by erw [one]; simp)
  erw [one] at a2 a3
  obtain ⟨n', hn', a3⟩ := a3 (List.cons_ne_nil _ _)
  erw [Party.Witness.first_one sg] at a3
  obtain ⟨acc, t, -, ev⟩ := a3
  rw [asm, Option.elim_some] at ev
  rw [drive_same (n' := n) (by rw [b1]; nofun) (by rw [a1]; nofun)] at r₁
  refine ⟨c', xs', n, hn, n', hn', t, w1, V, st, a1, a2.2 (List.cons_ne_nil _ _), ev, asm, acc, fun cnt j hj => ?_⟩
  obtain ⟨bt, q, v, note, g, ph, lk, vw, pl, ne⟩ := at' j (hl ▸ hj)
  have c₁' : Counted (w.x₃ wide old new) 1 (x₁ j) := by
    have := ((cnt j hj).approve (O := w.O) ctx m).round (O := w.O) (H := H) (E := E) (Ends := Ends) (dec := w.dec) (assemble := assemble) (me := w.you)
      (xs := fun j => ((w.run₂ H E Ends assemble n c' xs').2.2 j).approve w.O ctx m) (c := ((w.run₂ H E Ends assemble n c' xs').2.1.sign w.O (formatted ctx m) [] []).2)
      rfl le_rfl
    rwa [r₁] at this
  have past : Past c'.batch (V, note.length) ((round w.O H E Ends w.dec assemble w.you c₁ x₁).2.2 j) :=
    ⟨⟨q, ph⟩, bt, vw ▸ (c₁'.round rfl le_rfl).noted q ph lk v note g pl⟩
  refine ⟨note.length, by simpa using ne, ?_⟩
  obtain _ | _ | n' := n'
  · cases ev
  · rw [drive, r₁] at ev; cases ev
  · rw [Cast.run₂, drive, r₁]
    dsimp only
    rw [drive]; split
    · next e => rw [e] at past; exact past.drive ..
    · exact past
/-- One list of moves before the approvals and one after them serve all approvals with the digest of the message. -/
theorem Cast.Plot.signs (h : w.Plot wide H E Ends assemble k old new P Q (formatted ctx m) σ b) (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) :
    ∃ pre post base, pre.length + post.length ≤ 34 * w.here₁.length + 31 * w.here₂.length ∧ ∀ ap, w.Pass ap (formatted ctx m) →
      ∃ s, Reach w wide H E Ends (pre ++ w.approvals base ap ++ post) s ∧
        Signed w wide H E Ends assemble (pre ++ w.approvals base ap ++ post) s k old new P Q ap (formatted ctx m) σ b := by
  obtain ⟨l₀, seeds, procs, disk, len, opening, p₀, car, few, slot⟩ := h.carried
  obtain ⟨c, xs, n, hn, n', hn', t, w1, V, st, run⟩ := h.batch ⟨car.key.2.2.1, car.key.2.2.2.1⟩ hc hm
  have nd := h.second.nodup
  have p₁ := reach_joins h.second (job := .sign new.name 1 1) (fun _ => rfl) st slot (fun j hj =>
    let ⟨e, a, _, c⟩ := car.taken p₀ hj; ⟨by rw [a, Option.map_some, c], rfl, rfl⟩) nofun p₀ w.here₂ (fun _ => id) (few ▸ h.room.2.1)
  have go {ap l ys} (cnt : ∀ j ∈ w.here₂, Counted (w.x₃ wide old new) 1 (ys j)) (p : Reach w wide H E Ends l
      ⟨seeds, procs ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) ys), disk, [], ap, []⟩) (k d) : let zs := (w.run₂ H E Ends assemble k d ys).2.2
      Reach w wide H E Ends (l ++ w.sends H E Ends assemble w.you w.here₂ (2 * w.here₁.length) k d ys)
        ⟨seeds, procs ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) zs), disk, [], ap, []⟩ ∧
      ∀ j ∈ w.here₂, Counted (w.x₃ wide old new) 1 (zs j) := by
    obtain ⟨_, p', _, _, rfl, same, -, all⟩ := (Stage.first (xs := ys) (I := Counted (w.x₃ wide old new) 1) (st := False) fun j hj =>
      ⟨cnt j hj, (cnt j hj).stored⟩).drive (assemble := assemble) (me := w.you) nd (h.second.apart _) (fun _ => rfl)
      (fun x _ _ _ z => by rw [show ({ x with stored := none } : Member) = x by rw [← z.stored]]; exact z.step rfl le_rfl _ _)
      (fun _ z e => by simp [z.stored] at e) False.elim k p d
    obtain rfl := same id
    exact ⟨few ▸ p', fun j hj => (all j hj).1⟩
  obtain ⟨p₂, cnt⟩ := go (fun j hj => let ⟨_, a, e⟩ := Party.Witness.start_member st hj; e ▸ counted_join a) p₁ n c
  dsimp only at run
  generalize hr : w.run₂ H E Ends assemble n c xs = r at cnt p₂ run
  obtain ⟨a1, a2, ev, asm, acc, past⟩ := run
  replace past := past cnt
  refine ⟨?_, w.sends H E Ends assemble w.you w.here₂ (2 * w.here₁.length) n' (r.2.1.sign w.O (formatted ctx m) [] []).2 fun j => (r.2.2 j).approve w.O ctx m,
    2 * w.here₁.length, ?_, fun ap pass => ?_⟩
  · exact l₀ ++ w.here₂.map (fun j => .join (w.a₂ j) (w.c₂ old) (.sign new.name 1 1)) ++ w.sends H E Ends assemble w.you w.here₂ (2 * w.here₁.length) n c xs
  · have := Nat.mul_le_mul_right w.here₂.length hn; have := Nat.mul_le_mul_right w.here₂.length hn'
    rw [List.length_append, List.length_append, List.length_map]
    refine (Nat.add_le_add (Nat.add_le_add_left (length_sends ..) _) (length_sends ..)).trans ?_
    omega
  have same : (fun j => (r.2.2 j).approve w.O (ap j).1 (ap j).2) = fun j => (r.2.2 j).approve w.O ctx m := funext fun j => by
    have := (pass j).2.2
    simp only [Member.approve, if_pos hc, if_pos (pass j).1]
    rw [show w.O.digest 20 (0 :: byte (ap j).1.length :: (ap j).1 ++ (ap j).2) = w.O.digest 20 (0 :: byte ctx.length :: ctx ++ m) from this]
  have p₃ := play_approvals nd (a := ap) (fun j => ⟨(pass j).1, (pass j).2.1⟩) (fun j hj ps => by
    obtain ⟨e, he, nw⟩ := car.newcomers j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := disk.zipIdx) (p := fun x => decide (x.1.party = w.a₂ j ∧
      x.1.held.sharing.name = new.name ∧ x.2 ∉ ([] : List ℕ)))).2 ⟨(disk[i], i), by simp [List.mem_zipIdx_iff_getElem?], by simp [nw.1, nw.2.2.1]⟩)
    refine ⟨y, hy, ?_⟩
    have nm : y.1.held.sharing.name = new.name := by have := List.find?_some hy; exact (of_decide_eq_true this).2.1
    rcases car.only y.1 (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hy)) with ⟨i, -, x⟩ | ⟨i, -, x⟩
    · rw [x] at nm; exact absurd nm.symm h.apart.2.2
    · exact x.2.2.1) p₂ w.here₂ nd fun _ => id
  rw [List.map_congr_left (f := seat _ _ _ _ _) (g := seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) fun j => (r.2.2 j).approve w.O ctx m) fun j hj => by
    simp only [seat, if_pos hj, congrFun same j], few] at p₃
  obtain ⟨p₄, cnt'⟩ := go (fun j hj => (cnt j hj).approve (O := w.O) ctx m) p₃ n' (r.2.1.sign w.O (formatted ctx m) [] []).2
  generalize he : w.run₂ H E Ends assemble n' _ _ = e at cnt' p₄ past ev
  obtain ⟨V', acc'⟩ := Seeds.accepts_pure H (.of (new.rho, E new.rho) new.t) (formatted ctx m) σ
  have logs {y : Job × Bytes × Bytes × ℕ} : y ∈ ((procs ++ w.here₂.map (seat (w.c₂ old) w.a₂ w.slot₂ (.sign new.name 1 1) e.2.2)).flatMap
      fun x : Proc w.p Member => (logOf x.member).map (x.job, ·)) ↔ y ∈ (w.st seeds procs disk).opened logOf ∨
        ∃ j ∈ w.here₂, ∃ a ∈ (e.2.2 j).log, y = (.sign new.name 1 1, c.batch.sid, a) := by
    rw [List.flatMap_append, List.mem_append, State.opened, List.mem_dedup]
    refine or_congr_right ?_
    simp only [List.mem_flatMap, List.mem_map, exists_exists_and_eq_and, seat, mem_logOf, mem_gifted]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    obtain ⟨_, -, -, bt, -⟩ := past j hj
    exact ⟨fun ⟨a, ha, x⟩ => ⟨a, ha.resolve_left fun ⟨_, _, ⟨z, _⟩, _⟩ => (by rw [(cnt' j hj).task] at z; cases z), by rw [← x, bt]⟩,
      fun ⟨a, ha, x⟩ => ⟨a, .inr ha, by rw [x, bt]⟩⟩
  refine ⟨_, p₄, ⟨l₀, _, by simp only [List.append_assoc]; exact List.prefix_append .., p₀, car, rfl, List.prefix_append ..⟩, fun j hj => ?_,
    ⟨c, xs, n, n', t, w1, st, ?_⟩, fun x => by simp [eq_comm], ?_, ⟨rfl, rfl⟩, le_trans ?_ car.born, ?_⟩
  · obtain ⟨y, a, -, ey⟩ := car.taken p₀ hj
    exact (congrArg (Option.map _) ((held_eq (seeds := seeds) (procs := procs) _).trans a)).trans (congrArg some ey)
  · simp only [hr, same, he]
    exact ⟨a1, a2, ev, asm, fun j hj => List.mem_append_right _ (List.mem_map.2 ⟨j, hj, by rw [seat, ← (cnt' j hj).stored]⟩), l₀, opening, rfl⟩
  · rw [acc', Seeds.pure_true]
    by_contra no
    rw [acc', eq_false no] at acc
    simp [Env.Pr, Env.law_pure] at acc
  · refine (List.nodup_dedup _).length_le_of_subset fun y hy => ?_
    obtain ⟨x, hx, ex⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hy)
    rcases logs.1 (List.mem_dedup.1 hx) with hx | ⟨_, -, _, -, rfl⟩
    · exact List.mem_dedup.2 (List.mem_filterMap.2 ⟨x, hx, ex⟩)
    · cases ex
  · obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ h.second.some
    have each (j) (hj : j ∈ w.here₂) : (V, 1) ∈ (e.2.2 j).log ∧ ∀ a ∈ (e.2.2 j).log, a ≠ (V, 1) → a.2 = 0 := by
      obtain ⟨a, ne, -, -, ha⟩ := past j hj
      obtain ⟨rfl, z⟩ := only_one (cnt' j hj).le ha ne
      exact ⟨ha, z⟩
    refine sum_single (a := (Job.sign new.name 1 1, c.batch.sid, V, 1)) (List.nodup_dedup _)
      (List.mem_dedup.2 (logs.2 (.inr ⟨j₀, hj₀, _, (each j₀ hj₀).1, rfl⟩))) _ fun y hy ne => ?_
    rcases logs.1 (List.mem_dedup.1 hy) with hy | ⟨j, hj, a, ha, rfl⟩
    · exact List.sum_eq_zero_iff.1 car.tried _ (List.mem_map_of_mem hy)
    · exact (each j hj).2 a ha fun x => ne (by rw [x])
variable (w H E Ends) in
/-- The verdict on the signature under the new name, for the share `e` that the game finds in the second record. All clauses but the excuse hold at one key generation and
one attempt, and the count fails at no attempt. The excuse holds once the foreign keys and the approvals of `M` reach the threshold, and the game is won exactly if it does not. -/
def Judged (old new : Sharing) (ap : ℕ → Bytes × Bytes) (M : Bytes) (σ : Sig) (s : w.St) : Prop := ∃ e, e.record = w.c₂ old ∧ e.root = old.name ∧
  Lax w H E 1 1 (new.name, M, σ) s e ∧ ¬ Lax w H E 1 0 (new.name, M, σ) s e ∧
  (s.Excused w.κ w.ids w.O (·.sharing) e.root M ↔ (w.c₂ old).T ≤ foreign w.κ w.ids (w.c₂ old) + w.votes ap M) ∧
  (Won w H E Ends 1 1 (new.name, M, σ) s e ↔ foreign w.κ w.ids (w.c₂ old) + w.votes ap M < (w.c₂ old).T)
theorem Signed.judged (h : Signed w wide H E Ends assemble l s k old new P Q ap M σ b) (names : w.c₁.name w.O ≠ (w.c₂ old).name w.O) :
    Judged w H E Ends old new ap M σ s := by
  obtain ⟨l₀, s₀, -, -, car, disk, -⟩ := h.moved
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ car.second.some
  obtain ⟨e₀, m₀, n₀⟩ := car.newcomers j₀ hj₀
  rw [← disk] at m₀
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.disk) (p := fun x => decide (x.held.sharing.name = new.name))).2
    ⟨e₀, m₀, by simp [n₀.2.2.1]⟩)
  obtain ⟨j, -, nw⟩ := (car.only e (disk ▸ List.mem_of_find?_eq_some he)).resolve_left fun ⟨i, _, x⟩ => by
    have := List.find?_some he
    rw [x] at this
    exact car.key.2.2.2.2 (of_decide_eq_true this).symm
  have tried : ((s.opened logOf).map (·.2.2.2)).sum = 1 := h.tried
  have lax : Lax w H E 1 1 (new.name, M, σ) s e := ⟨he, by rw [nw.2.2.1]; exact h.accepted, nw.2.2.2.2.2.2.2.2, by simp [State.Broken, h.clean.2], h.born, tried.le⟩
  have count (c : Committee) (g : Sharing) (hc : c = w.c₂ old) (hg : g = new) : (Finset.univ.filter fun j => j ∉ w.p.C ∧
      (identity w.κ w.ids j []).vk ∈ c.keys ∧ (j, c.name w.O, (g.rho, g.t), M) ∈ s.approved).card = w.votes ap M := by
    subst hc hg
    rw [Cast.votes, List.countP_eq_length_filter, ← List.length_map w.a₂, ← List.toFinset_card_of_nodup ((car.second.nodup.filter _).map_on fun i hi j hj =>
      car.second.inj (List.mem_of_mem_filter hi) (List.mem_of_mem_filter hj))]
    refine congrArg _ (Finset.ext fun x => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.approved, Prod.mk.injEq, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, i, hi, a, c⟩ => ⟨i, ⟨hi, c.symm⟩, a.symm⟩, fun ⟨i, ⟨hi, c⟩, a⟩ =>
      ⟨a ▸ (car.second.honest i hi).1, a ▸ (car.second.honest i hi).2.2, i, hi, a.symm, c.symm⟩⟩
  have ex : s.Excused w.κ w.ids w.O (·.sharing) e.root M ↔ (w.c₂ old).T ≤ foreign w.κ w.ids (w.c₂ old) + w.votes ap M := by
    refine ⟨fun ⟨y, hy, _, _, many⟩ => ?_, fun many => ⟨e, List.mem_of_find?_eq_some he, rfl, lax.2.2.1, ?_⟩⟩
    · rcases car.only y (disk ▸ hy) with ⟨i, -, rfl⟩ | ⟨i, -, x⟩
      · rw [Finset.filter_eq_empty_iff.2 fun j _ ⟨_, _, a⟩ => by
          obtain ⟨_, -, a⟩ := (h.approved _).1 a
          exact names (congrArg (·.2.1) a)] at many
        exact absurd many car.first.many.not_ge
      · dsimp only at many
        rwa [count _ _ x.2.2.2.2.2.2.1 x.2.2.1, x.2.2.2.2.2.2.1] at many
    · dsimp only
      rwa [count _ _ nw.2.2.2.2.2.2.1 nw.2.2.1, nw.2.2.2.2.2.2.1]
  refine ⟨e, nw.2.2.2.2.2.2.1, nw.2.2.2.2.2.2.2.1, lax, fun z => by have := z.2.2.2.2.2; omega, ex, ?_⟩
  rw [← not_le, ← ex]
  exact ⟨fun z => z.2.2.2.2.1, fun z => ⟨lax.1, lax.2.1, lax.2.2.1, lax.2.2.2.1, z, lax.2.2.2.2⟩⟩
theorem Reach.lax_pos (h : Reach w wide H E Ends l s) {NG N out e} (lax : Lax w H E NG N out s e) :
    0 < laxGame w.p w.κ w.K (fun g => machine (oracles w.κ g) H E Ends w.dec) wide H E NG N (script l out) := by
  obtain ⟨name, m, σ⟩ := out
  obtain ⟨V, acc⟩ := Seeds.accepts_pure H (.of (e.held.sharing.rho, E e.held.sharing.rho) e.held.sharing.t) m σ
  unfold laxGame
  refine h.pos _ (P := V ∧ e.fit ∧ ¬ s.Broken logOf e.root ∧ (s.born logOf).length ≤ NG ∧ ((s.opened logOf).map (·.2.2.2)).sum ≤ N) ?_
    ⟨Seeds.pure_true.1 (acc ▸ lax.2.1), lax.2.2⟩
  dsimp only
  erw [lax.1]
  dsimp only
  erw [acc]
  exact Party.Witness.mem_pure _
end Gyre.Party.Many.Witness
