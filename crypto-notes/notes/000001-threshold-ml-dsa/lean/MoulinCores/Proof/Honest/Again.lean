import MoulinCores.Statement.Again
import MoulinCores.Proof.Honest.Mixed

/-! # A nonce and unspent blocks serve again -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
namespace Honest
variable {p : Profile} (v : Choices p) (S : Finset p.Party) (opened : ℕ)

/-- The blocks that pass on, the slots with new blocks, and the births of the blocks of the second attempt. -/
def carried (b : p.Slot) : Option Name := if opened ≤ p.stage b then some (2, 0) else none
def fresh (p : Profile) (opened : ℕ) : List p.Slot := (List.finRange p.slots).filter (p.stage · < opened)
def bornAt (b : p.Slot) : Name := (carried opened b).getD (4, 0)
/-- All signers close the first attempt, and a second batch takes its items on. -/
def carry : Adversary p (List (Vec 6 Fq)) := do
  all S 2 (.close 0); ask (.propose (reqAt v (carried opened))); all S 4 .join
  (fresh p opened).forM fun b => do let _ ← ask (.act 4 (.block 0 b v.named))
  roundOn v S 4
/-- The calls of the vault for the second attempt. -/
def remake : OnVault p (List (Vec 6 Fq)) := do
  (fresh p opened).forM fun b => call (Ask.block ((4, 0), b) v.named)
  rounds v 4 S (bornAt opened)

theorem output_four (k : Public) (msg : Bytes) (w : High) : output (p := p) 4 k msg w = (do
    let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
    let some (some z) ← ask (.act 4 (.ask 0)) | pure none
    let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
    let σ := signature k ct c w z
    pure (if ← accepts hash 55 k.pk msg σ then some σ else none)) := by
  refine congrArg (Bind.bind _) (funext fun r => ?_)
  rcases r with _ | _ | _ <;> rfl
theorem again_eq (msg₀ msg : Bytes) : again v opened msg₀ msg = ask .key >>= fun
    | some k => first v (crew v) >>= fun _ => kitAt v (crew v) 3 >>= fun _ => topAll (crew v) 2 msg₀ >>= fun o =>
      broken (crew v) opened (o.getLastD 0) >>= fun _ => carry v (crew v) opened >>= fun _ => second (crew v) 4 k msg
    | none => pure none := by
  simp only [again, first, makeKit, makeNonce, makeTry, roundOn, kitAt, broken, carry, second, rest, topAll, batch, output_four, bind_assoc, pure_bind]
  congr 1; funext k; cases k <;> rfl

variable {v S opened} {H : Bytes → Out} {key : Key} {N : Counts} {k : Public} {C : Finset p.Party}
theorem carried_eq {b : p.Slot} {a : Name} : carried opened b = some a ↔ opened ≤ p.stage b ∧ a = (2, 0) := by
  unfold carried; split_ifs with h <;> simp [h, eq_comm]
theorem carried_none {b : p.Slot} : carried opened b = none ↔ p.stage b < opened := by unfold carried; split_ifs with h <;> simp <;> omega

variable (v k C opened) in
/-- What the second batch needs of the book. -/
def Given (B : Book p) : Prop := (B.key = some k ∧ B.spoiled = ∅ ∧ B.releases = (fun _ _ => none) ∧ B.asked = ∅ ∧ B.tests = 0) ∧
  B.requests = [req v .kits, req v .nonces, req v .attempts, req v .kits] ∧ Tidy B ∧ B.splits 1 = (some fun _ => v.points) ∧
  (∀ b, .block ((2, 0), b) ∈ B.made) ∧ B.tries ≤ 1 ∧ B.tops (4, 0) = (fun _ => none) ∧ B.opens (4, 0) = (fun _ _ => none) ∧
  ∀ j ∈ hon v C, Mid opened opened opened (loc B j)

theorem seg_carry {B₂ : Book p} (h : Given v opened k C B₂) (hN : 2 ≤ N.tries) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) :
    ∃ B₃, Seg H key N C (carry v (hon v C) opened) B₂ B₃ (remake v (hon v C) opened) ∧ ReadyAt v 4 C (carried opened) k B₃ := by
  obtain ⟨⟨k₂, sp, rel, ak, ts⟩, q₂, tidy, spl, made, tr, tops, opens, mid⟩ := h
  let G (l : List (Request p)) (m : Set (Item p)) (B : Book p) : Prop :=
    B = { B₂ with requests := l, status := B.status, held := B.held, phase := B.phase, made := m }
  have keep {l m B} (g : G l m B) (s h ph) : G l m { B with status := s, held := h, phase := ph } := by simp only [G]; rw [g]
  let L (s : Status) (h : Hold) (x : Loc p) : Prop := x.status 4 = s ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some h ∧
    ∀ b, opened ≤ p.stage b → x.held (.block ((2, 0), b)) = some h
  have t4 := tidy 4 (by rw [q₂]; rfl)
  obtain ⟨B₃, i₃, s₃⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ => G B₂.requests B₂.made) (fun x => x.status 4 = .idle ∧ Mid opened opened opened x) (L .idle .free))
    (f := fun j => ask (.act 2 (.close 0 j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      have u (y) (h : Unspent (loc B j) y) : (loc (B.close j (2, 0)) j).held y = some .free := by
        rcases h with h | h <;> simp only [loc] at h <;> simp [loc, Book.close, Book.mark, Book.setPhase, h]
      refine ⟨B.close j (2, 0), i.next (keep i.1 _ _ _) ⟨this.1, u _ (.inr this.2.1), u _ this.2.2.1, fun b hb => u _ (this.2.2.2.1 b hb)⟩
        fun l hl => loc_close B hl _, Seg.skip (a := some ()) (.quiet ?_) (.pure _ _)⟩
      rw [step_act (k := k) (r := req v .attempts) (by rw [i.1]; exact k₂) (by rw [i.1, q₂]; rfl), Book.act])
    (B := B₂) (.start rfl fun j hj => ⟨t4.1 j, mid j hj⟩)
  obtain ⟨g₃, l₃⟩ := i₃.done
  let reqs := [req v .kits, req v .nonces, req v .attempts, req v .kits, reqAt v (carried opened)]
  have at4 {m B} (g : G reqs m B) : B.key = some k ∧ B.requests[4]? = some (reqAt v (carried opened)) := by rw [g]; exact ⟨k₂, rfl⟩
  obtain ⟨B₄, i₄, s₄⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ => G reqs B₂.made) (L .idle .free) (L .joined (.locked 4)))
    (f := fun j => ask (.act 4 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      have q : B.requests = reqs := by rw [i.1]
      refine ⟨_, ?_, seg_join' (k := k) (r := reqAt v (carried opened)) ⟨rfl, rfl⟩ (at4 i.1).1 (at4 i.1).2 hj this.1 fun y h => ?_⟩
      · refine i.next (keep i.1 _ _ _) ?_ fun l hl => by rw [loc_setStatus _ hl, loc_mark _ hl]
        refine ⟨by simp [loc, Book.setStatus], by simpa [loc, Book.setStatus, Book.mark, carries_at] using this.2.1,
          by simp [loc, Book.setStatus, Book.mark, carries_at], fun b hb => ?_⟩
        simp only [loc, Book.setStatus, Book.mark, update_self]
        exact if_pos ((carries_at _).2 (.inr ⟨b, _, carried_eq.2 ⟨hb, rfl⟩, rfl⟩))
      · rcases (carries_at y).1 h with rfl | ⟨b, a, c, rfl⟩
        · exact ⟨this.2.2.1, req v .nonces, by rw [q]; rfl, rfl, fun _ _ => rfl⟩
        · obtain ⟨c', rfl⟩ := carried_eq.1 c
          exact ⟨this.2.2.2 b c', req v .attempts, by rw [q]; rfl, rfl, fun _ _ => rfl⟩)
    (B := { B₃ with requests := B₃.requests ++ [reqAt v (carried opened)] }) (.start (by simp only [G]; rw [g₃, q₂]; rfl) l₃)
  obtain ⟨g₄, l₄⟩ := i₄.done
  obtain ⟨B₅, ⟨g₅, l₅⟩, s₅⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := fun d B => G reqs {y | y ∈ B₂.made ∨ ∃ b ∈ d, y = .block ((4, 0), b)} B ∧ ∀ j ∈ hon v C, L .joined (.locked 4) (loc B j))
    (f := fun b => ask (.act 4 (.block 0 b v.named)) >>= fun _ => pure ()) (g := fun b => call (Ask.block ((4, 0), b) v.named))
    (fresh p opened) []
    (fun d b rest B e i => by
      have nb : b ∉ d := fun h => by
        have n : (fresh p opened).Nodup := (List.nodup_finRange p.slots).filter _
        rw [← List.nil_append (fresh p opened), e, List.nodup_append] at n
        exact n.2.2 b h b (by simp) rfl
      have lt : p.stage b < opened := by
        have : b ∈ fresh p opened := by rw [← List.nil_append (fresh p opened), e]; simp
        simpa [fresh] using this
      have s : Seg H key N C (ask (.act 4 (.block 0 b v.named))) B { B with made := insert (.block ((4, 0), b)) B.made }
          (some <$> call (Ask.block ((4, 0), b) v.named)) := by
        refine .one ?_
        rw [step_act (at4 i.1).1 (at4 i.1).2, Book.act]
        refine (if_pos ⟨fun j hj => ne_idle (i.2 j hj).1 (by simp), (new_at _).2 ⟨b, carried_none.2 lt, rfl⟩, fun h => ?_⟩).trans
          (by simp only [Functor.map_map])
        rw [i.1] at h
        exact h.elim (fun h => t4.2.1 _ h rfl) fun ⟨b', m, e⟩ => nb (by cases e; exact m)
      refine ⟨{ B with made := insert (.block ((4, 0), b)) B.made }, ⟨?_, i.2⟩, ?_⟩
      · simp only [G]; rw [i.1]; congr 1; ext y; simp [or_and_right, exists_or, or_assoc, or_left_comm, or_comm]
      · simpa only [bind_map_left, bind_pure_unit] using s.bind fun _ => Seg.pure () _)
    (B := B₄) ⟨by simp only [G]; rw [g₄]; simp, l₄⟩
  obtain ⟨B₆, s₆, g₆, l₆⟩ := seg_roundAt (H := H) (key := key) (N := N) (C := C) (k := k) (n := 4) (cs := carried opened) (B₀ := B₅) (by simp)
    (at4 g₅).1 (at4 g₅).2 (by rw [g₅]; exact sp) (by rw [g₅]; exact spl)
    (fun b => by
      rw [g₅]
      cases e : carried opened b with
      | none => exact .inr ⟨b, by simpa [fresh] using carried_none.1 e, rfl⟩
      | some a => obtain ⟨-, rfl⟩ := carried_eq.1 e; exact .inl (made b))
    (by rw [g₅]; exact (t4.2.2 0).1) (by rw [g₅]; exact (t4.2.2 0).2.1) (by rw [g₅]; exact (t4.2.2 0).2.2) (by rw [g₅]; show B₂.tries < _; omega) hu
    fun j hj => ⟨(l₅ j hj).1, (l₅ j hj).2.1, (l₅ j hj).2.2.1, fun b a e => by obtain ⟨c, rfl⟩ := carried_eq.1 e; exact (l₅ j hj).2.2.2 b c⟩
  obtain ⟨⟨k1, -, k3, k4, k5, k6, k7⟩, k8, -⟩ := g₆
  rw [forM_pure] at s₃ s₄
  refine ⟨B₆, s₃.skip ((seg_propose _ _).skip (s₄.skip (s₅.bind fun _ => s₆))), ⟨k1.trans (at4 g₅).1, by rw [k8, g₅]; exact ⟨rfl, rfl⟩,
    fun _ _ => by rw [k4, g₅]; exact congrFun opens _, by rw [k5, g₅]; exact congrFun rel _, by rw [k6, g₅]; simp [ak], by rw [k7, g₅]; exact ts⟩,
    by rw [k3, g₅]; exact tops, fun j hj => ⟨⟨(l₆ j hj).2.1, fun b _ => (l₆ j hj).2.2.1 b, fun _ => (l₆ j hj).1⟩, (l₆ j hj).2.2.2⟩⟩

/-- From the end of the first batch of attempts to the end of the first attempt. -/
theorem middle (ok : p.Ok) (hC : #C ≤ p.f) (hu : ∑ j ∈ hon v C, v.points.unit j = 1) {B₁ : Book p} (h₁ : Prepared v k C B₁) (r₁ : Room v C B₁)
    (t₁ : Tidy B₁) (msg₀ : Bytes) : ∃ B₂, Seg H key N C (kitAt v (hon v C) 3) B₁ B₂ (call (Ask.kit (3, 0) v.pool)) ∧ ∀ V, ∃ B₃ o,
      Det H key N C V (topAll (hon v C) 2 msg₀) B₂ B₃ o ∧ ∀ w, ∀ x ∈ (lawWith (host H key N C) (broken (hon v C) opened w) (B₃, V)).support,
        x.2.2 = V ∧ msg₀ ∈ x.2.1.signed ∧ Given v opened k C x.2.1 := by
  obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, rq, hl⟩ := h₁
  obtain ⟨B₂, s₂, e₂, m₂, p₂, l₂⟩ := seg_kitAt (H := H) (key := key) (N := N) (n := 3) (by simp) q1 q2 t₁ (by rw [rq]; rfl) hu
  have t₂ := (s₂.tidy t₁).1
  have held (j) (hj : j ∈ hon v C) : HoldsAt 2 (fun _ => none) 0 (loc B₂ j) ∧ (loc B₂ j).phase (2, 0) = some (.ready, { msg := [] }) := by
    obtain ⟨a, b, c, d⟩ := hl j hj
    have u {y s} (h : (loc B₁ j).held y = some s) (ne : y ≠ .kit (3, 0)) (hs : s ≠ .locked 3) : (loc B₂ j).held y = some s :=
      ((l₂ j hj).2 y ne fun e => hs (Option.some.inj (h.symm.trans e))).trans h
    exact ⟨⟨u b nofun nofun, fun s _ => u (c s) nofun nofun, fun _ => u a (by simp) nofun⟩, (congrFun (l₂ j hj).1 _).trans d⟩
  refine ⟨B₂, s₂, fun V => ?_⟩
  obtain ⟨B₃, o, s₃, -, hs, -, fr, l₃⟩ := det_topAll (H := H) (key := key) (N := N) (msg := msg₀) (v := v) (n := 2) (C := C) (cd := fun _ => none)
    (k := k) (B := B₂) ⟨by rw [e₂, RecordAt]; simp only [rq, q4, q5, q6, q7]; exact ⟨q1, ⟨rfl, rfl⟩, fun _ _ => trivial, trivial, by simp, trivial⟩,
      by rw [e₂]; simp only [q3], held⟩ (hon_nonempty ok hC) V
  refine ⟨B₃, o, s₃, fun w x hx => ?_⟩
  have kp := keeps_broken opened w B₃ V x hx
  have al := broken_ends (k := k) (B₀ := B₃) (by rw [fr.1, e₂]; exact q1) (by rw [fr.1, e₂]; simp only [rq]; rfl) opened w
    ⟨⟨rfl, fun _ _ => rfl⟩, fun j hj => ⟨(l₃ j hj).1.2.2 (Nat.zero_le _), .inl (l₃ j hj).1.1, fun s e => .inl ((l₃ j hj).1.2.1 s e),
      fun u => by rw [(l₃ j hj).2]; simp⟩⟩ V x hx
  have f {β : Type} (π : Book p → β) (h : ∀ B o h ph, π { B with opens := o, held := h, phase := ph } = π B)
      (h' : ∀ B t s ph, π { B with tops := t, signed := s, phase := ph } = π B) : π x.2.1 = π B₂ := by rw [al.1.1, h, fr.1, h']
  refine ⟨kp.1, kp.2 hs, by rw [al.1.1, fr.1, e₂]; exact ⟨q1, q2, q5, q6, q7⟩, by rw [al.1.1, fr.1, e₂]; simp only [rq]; rfl,
    by rw [al.1.1, fr.1]; exact t₂, (f (·.splits 1) (by intros; rfl) (by intros; rfl)).trans (p₂.trans r₁.1),
    fun b => f (·.made) (by intros; rfl) (by intros; rfl) ▸ m₂ (r₁.2.1 b), by rw [al.1.1, fr.1, e₂]; exact r₁.2.2.2.2.2.1, ?_, ?_, al.2⟩
  · rw [al.1.1]; show B₃.tops (4, 0) = _; rw [fr.2.2 _ (by simp), e₂]; simp only [q3]
  · rw [al.1.2 _ (by simp), fr.1, e₂]; simp only [q4]

/-- The ends of the run with two attempts. -/
theorem again_ends (h : Runs key N v) (hN : 2 ≤ N.tries) (H : Bytes → Out) (opened : ℕ) (msg₀ msg : Bytes) :
    let run := fixed H ((around ∅ N (again v opened msg₀ msg)).serve (keeper key) {})
    let Path (V₁ : Vault p) (y : List (Vec 6 Fq) × Vault p) := (∃ d, (d, V₁) ∈ (lawWith (Vault.answer key) (prepare v) {}).support) ∧
      ∃ z ∈ (Vault.answer key (.kit (3, 0) v.pool) V₁).support, y ∈ (lawWith (Vault.answer key) (remake v (crew v) opened) z.2).support
    (∀ r ∈ run.support, (∃ V₁ d, Path V₁ (d, r.2)) ∧ msg₀ ∈ r.1.2.signed ∧ msg ∈ r.1.2.signed ∧
      (Pass H key msg r.2 4 → r.1.1 = some (sigOf H key msg r.2 4))) ∧ ∀ V₁ y, Path V₁ y → ∃ r ∈ run.support, r.2 = y.2 := by
  intro run Path
  obtain ⟨ok, hN₁, hN', hu, -, -, ht⟩ := h
  have e₀ : crew v = hon v ∅ := sdiff_empty.symm
  replace hu : ∑ j ∈ hon v ∅, v.points.unit j = 1 := e₀ ▸ hu
  have hC : #(∅ : Finset p.Party) ≤ p.f := Nat.zero_le _
  obtain ⟨B₁, ⟨h₁, r₁⟩, s₁⟩ := seg_first (H := H) (key := key) (k := key.pub) hu (hon_nonempty ok hC) hN₁
  obtain ⟨B₂, s₂, mid⟩ := middle (H := H) (key := key) (N := N) (opened := opened) ok hC hu h₁ r₁ (s₁.tidy fun _ _ => by simp).1 msg₀
  have mem (r) : r ∈ run.support ↔ ∃ x ∈ (lawWith (host H key N ∅) (first v (hon v ∅) >>= fun _ => kitAt v (hon v ∅) 3 >>= fun _ =>
      topAll (hon v ∅) 2 msg₀ >>= fun o => broken (hon v ∅) opened (o.getLastD 0) >>= fun _ => carry v (hon v ∅) opened >>= fun _ =>
      second (hon v ∅) 4 key.pub msg) ({ key := some key.pub, keyed := True }, {})).support, ((x.1, x.2.1), x.2.2) = r := by
    simp only [run]
    rw [fixed_serve, around_eq, lawWith_serve]
    show r ∈ ((lawWith (host H key N ∅) _ _).map _).support ↔ _
    rw [again_eq, e₀, lawWith_seq, det_key ht, PMF.mem_support_map_iff]
    exact exists_congr fun x => and_congr_left fun _ => by rw [show ∀ a f, (pure a : PMF _).bind f = f a from PMF.pure_bind]
  simp only [Path, show prepare v = prepare v (hon v ∅) by rw [← e₀], e₀]
  refine ⟨fun r hr => ?_, fun V₁ y ⟨⟨d, a⟩, z, b, c⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem r).1 hr
    obtain ⟨x₁, a, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y₁, a', rfl⟩ := s₁.mem.1 a
    obtain ⟨x₂, b, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y₂, b', rfl⟩ := s₂.mem.1 b
    obtain ⟨B₃, o, s₃, br⟩ := mid y₂.2
    obtain ⟨x₃, c, hx⟩ := mem_lawWith_seq.1 hx
    rw [s₃] at c; obtain rfl := (PMF.mem_support_pure_iff _ _).1 c
    obtain ⟨x₄, c, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨c₁, c₂, c₃⟩ := br _ x₄ c
    obtain ⟨B₅, s₅, h₅⟩ := seg_carry (H := H) (key := key) c₃ hN hu
    obtain ⟨x₅, d, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y₅, d', rfl⟩ := s₅.mem.1 d
    have := second_ends ok hC hN' h₅ y₅.2 x hx
    rw [lawWith_call] at b'
    exact ⟨⟨y₁.2, y₅.1, ⟨_, a'⟩, y₂, b', by rw [show _ = _ from this.1, ← show _ = y₂.2 from c₁]; exact d'⟩, this.2.2.1 ((s₅.tidy c₃.2.2.1).2 c₂), this.2.1, this.1 ▸ this.2.2.2⟩
  · obtain ⟨B₃, o, s₃, br⟩ := mid z.2
    obtain ⟨x₄, e⟩ := (lawWith (host H key N ∅) (broken (hon v ∅) opened (o.getLastD 0)) (B₃, z.2)).support_nonempty
    obtain ⟨c₁, -, c₃⟩ := br _ x₄ e
    obtain ⟨B₅, s₅, h₅⟩ := seg_carry (H := H) (key := key) c₃ hN hu
    obtain ⟨x, hx⟩ := (lawWith (host H key N ∅) (second (hon v ∅) 4 key.pub msg) (B₅, y.2)).support_nonempty
    refine ⟨_, (mem _).2 ⟨x, ?_, rfl⟩, (second_ends ok hC hN' h₅ y.2 x hx).1⟩
    exact mem_lawWith_seq.2 ⟨_, s₁.mem.2 ⟨_, a, rfl⟩, mem_lawWith_seq.2 ⟨_, s₂.mem.2 ⟨z, by rwa [lawWith_call], rfl⟩,
      mem_lawWith_seq.2 ⟨(o, B₃, z.2), by rw [s₃]; exact (PMF.mem_support_pure_iff _ _).2 rfl, mem_lawWith_seq.2 ⟨x₄, e,
        mem_lawWith_seq.2 ⟨_, s₅.mem.2 ⟨y, c₁ ▸ c, rfl⟩, hx⟩⟩⟩⟩⟩

theorem blocks_keep (n : ℕ) (l : List p.Slot) (V : Vault p) :
    ∀ r ∈ (lawWith (Vault.answer key) (l.forM fun b => call (Ask.block ((n, 0), b) v.named)) V).support, r.2.tries = V.tries := by
  induction l generalizing V with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]
  | cons b l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hx
    obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    rw [ih _ r hr, (PMF.mem_support_pure_iff _ _).1 hx]
/-- New blocks can all have the residues `ξ` and the coins `ω`. -/
theorem blocks_reach (n : ℕ) (l : List p.Slot) (V : Vault p) {ξ ω} (hω : ω ∈ (p.coins v.named ξ).support) :
    ∃ r ∈ (lawWith (Vault.answer key) (l.forM fun b => call (Ask.block ((n, 0), b) v.named)) V).support, r.2.kits = V.kits ∧ r.2.nonces = V.nonces ∧
      (∀ b ∈ l, r.2.cores ((n, 0), b) = ⟨v.named, ξ, ω⟩) ∧ ∀ β : Block p, β.1 ≠ (n, 0) → r.2.cores β = V.cores β :=
  some_forM (h := Vault.answer key) (f := fun b => call (Ask.block ((n, 0), b) v.named))
    (Inv := fun d V' => V'.kits = V.kits ∧ V'.nonces = V.nonces ∧ (∀ b ∈ d, V'.cores ((n, 0), b) = ⟨v.named, ξ, ω⟩) ∧
      ∀ β : Block p, β.1 ≠ (n, 0) → V'.cores β = V.cores β) l []
    (fun d b V' i => by
      refine ⟨((), { V' with cores := update V'.cores ((n, 0), b) ⟨v.named, ξ, ω⟩ }), ?_, i.1, i.2.1, fun b' hb => ?_,
        fun β e => (update_of_ne (fun c => e (by rw [c])) _ _).trans (i.2.2.2 β e)⟩
      · rw [lawWith_call]
        exact (PMF.mem_support_bind_iff _ _ _).2 ⟨ξ, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
          ⟨ω, hω, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
      · by_cases e : b' = b
        · simp [e]
        · simpa [e] using i.2.2.1 b' (by simpa [e] using hb))
    ⟨rfl, rfl, by simp, fun _ _ => rfl⟩
/-- The point and the arc of the first attempt, from its blocks. -/
theorem rounds_arc (V : Vault p) : ∀ r ∈ (lawWith (Vault.answer key) (rounds v 2 S) V).support, ∀ i, let core := V.cores ((2, 0), p.slot i)
    (r.2.tries (2, 0)).point i = core.residue i + 16 * p.moved (p.total r.1) i ∧
    (r.2.tries (2, 0)).arc i = (r.2.tries (2, 0)).dither i - p.lift core.named v.named (p.total r.1) core.residue core.coins i := by
  intro r hr
  obtain ⟨x₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at h₁ h₃
  obtain ⟨U, -, h₁⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₁
  have := all_mapM (h := Vault.answer key) (f := fun j => call (Ask.enter (2, 0) j 0 0))
    (Inv := fun _ _ V' => (V'.tries (2, 0)).plan = plan v S ∧ V'.cores = V.cores) S.toList [] []
    (fun d j rest o V e i r hr => by
      rw [lawWith_call, mem_enter i.1] at hr
      obtain ⟨y, -, a, -, rfl⟩ := hr
      simpa only [entered, update_self] using i)
    (s := x₁.2) (by rw [(PMF.mem_support_pure_iff _ _).1 h₁]; exact ⟨by simp, rfl⟩) x₂ h₂
  rw [mem_lawWith_pure.1 hr, (PMF.mem_support_pure_iff _ _).1 h₃]
  simp [this.1, this.2, plan_block]
theorem fit_noise (A : Mat) (U : Dither) (ξ : Vec 6 Fq) : ξ = U.modq + 16 * image A (0, centred fun i => (ξ i - U.modq i) * 16⁻¹) := by
  rw [Common.image, modq_centred, modq_zero, app_zero]
  funext i
  simp only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, Pi.zero_apply]
  linear_combination (U.modq i - ξ i) * sixteen_inv
end Honest
open Honest

theorem servesAgain (hv : Verdict) : ServesAgain := by
  intro p H key N v opened msg₀ msg h hN run
  obtain ⟨ends, reach⟩ := again_ends h hN H opened msg₀ msg
  obtain ⟨ok, -, -, -, h1, h2, hk⟩ := h
  have ne := crew_nonempty (v := v) ok
  have le := (crew_card (v := v) ok).le
  have kit {V : Vault p} {z} (hz : z ∈ (Vault.answer key (.kit (3, 0) v.pool) V).support) :
      z.2.tries = V.tries ∧ z.2.cores = V.cores ∧ z.2.nonces = V.nonces ∧ z.2.kits (0, 0) = V.kits (0, 0) := by
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
    rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact ⟨rfl, rfl, rfl, by simp⟩
  refine ⟨fun r hr => ?_, fun hw hc => ?_⟩
  · intro t₀ t ct c σ
    obtain ⟨⟨V₁, d, ⟨d₁, a⟩, z, hz, hy⟩, e₂, e₃, e₄⟩ := ends r hr
    obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
    have b := rounds_rounded ok ne le _ _ hy
    have p₀ : t₀.plan = plan v (crew v) := by
      rw [← (prepare_ends ok ne le _ a).2, ← (kit hz).1, ← blocks_keep _ _ _ x hx]; exact congrArg (·.plan) (b.2.2 (2, 0) (by simp))
    have p₁ : t.plan = _ := b.2.1
    refine ⟨e₂, e₃, by rw [p₀, p₁]; rfl, fun s hs => by rw [p₀, p₁]; exact congrArg (·.getD (4, 0)) (carried_eq.2 ⟨hs, rfl⟩),
      fun r5 r13 hc hw hb hz he hh => ?_⟩
    have hR := b.1
    have valid : Valid H key.pub.pk msg σ := by
      refine completes H key msg t.arc t.noise t.dither _ _ (low_eq hR c) (fun i => hR.arc (fit_sampleInBall _ hc) h2 (hw i)) hz ?_ hh
      have := (cells_le p d).2 r5 r13 hR.1
      have := size_add_le (centred (d.sum - p.moved (p.total d) + 261888)) (scale c (low key.pub.2) - t.noise.2)
      rw [sub_add_eq_add_sub, add_sub_assoc]
      exact this.trans_lt (by omega)
    exact ⟨e₄ ⟨hc, hw, hb, valid⟩, valid⟩
  · obtain ⟨E, hE, U, y', pass⟩ := good_draw (v := v) hv ok h1 h2 hk (List.replicate #(crew v) 0) hw (hc msg (by simp))
    set c₀ := sampleInBall (H (commitment H key.pub.pk msg₀ 0)) with hc₀
    let J := p.total (List.replicate #(crew v) 0)
    let ξ₂ : Vec 6 Fq := U.modq + 16 * image key.1.2 (0, y')
    let ξ : Vec 6 Fq := fun i => if p.stage (p.slot i) < opened then 16 * scale c₀ (modq key.2.2) i - 16 * p.moved J i else ξ₂ i
    obtain ⟨ω, hω⟩ := (p.coins v.named ξ).support_nonempty
    obtain ⟨ω₂, hω₂⟩ := (p.coins v.named ξ₂).support_nonempty
    let n : Nonce := ⟨⟨v.cover, (fun i => (cross 0 key.2.1 i : Short)) - ∑ U, v.cover U - 0⟩, 0, 0⟩
    let V₁ : Vault p := { kits := update (fun _ => ⟨0, 0, 0⟩) (0, 0) ⟨v.pool, 0, E⟩ }
    let V₂ : Vault p := { V₁ with nonces := update V₁.nonces (1, 0) n }
    have m₁ : ((), V₁) ∈ (lawWith (Vault.answer key) (call (Ask.kit (0, 0) v.pool)) {}).support := by
      rw [lawWith_call]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
        ⟨E, hE, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
    have m₂ : (n.reply, V₂) ∈ (lawWith (Vault.answer key) (call (Ask.nonce (1, 0) v.cover)) V₁).support := by
      rw [lawWith_call]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, table_support.2 fun _ => by simp, (PMF.mem_support_bind_iff _ _ _).2
        ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
    obtain ⟨x₃, m₃, a1, a2, a3, -⟩ := blocks_reach (v := v) (key := key) 2 (List.finRange p.slots) V₂ hω
    have core (b) : x₃.2.cores ((2, 0), b) = ⟨v.named, ξ, ω⟩ := a3 b (by simp)
    obtain ⟨x₄, m₄, b1, b2, b3, b4, b5, -⟩ := rounds_reach (v := v) (n := 2) (V := x₃.2) (born := fun _ => (2, 0))
      (U := fun i => p.lift v.named v.named J ξ ω i) ok ne ((funext fun i => by rw [residues, core]).trans (fit_noise key.1.2 _ ξ))
    have arc := rounds_arc _ x₄ m₄
    simp only [core, b1, b5] at arc
    obtain ⟨z, hz⟩ := (Vault.answer key (.kit (3, 0) v.pool) x₄.2).support_nonempty
    obtain ⟨x₅, m₅, c1, c2, c3, c4⟩ := blocks_reach (v := v) (key := key) 4 (fresh p opened) z.2 hω₂
    obtain ⟨x₆, m₆, d1, d2, d3, -, d5, d6⟩ := rounds_reach (v := v) (n := 4) (V := x₅.2) (born := bornAt opened) (U := U) (y' := y') ok ne
      (funext fun i => by
        rw [residues, bornAt]
        cases e : carried opened (p.slot i) with
        | none => rw [Option.getD_none, c3 _ (by simpa [fresh] using carried_none.1 e)]
        | some a =>
          obtain ⟨s, rfl⟩ := carried_eq.1 e
          rw [Option.getD_some, c4 _ (by simp), (kit hz).2.1, b4, core]; exact if_neg (not_lt.2 s))
    have b := rounds_rounded ok ne le _ x₆ m₆
    have ps := pass 4 x₆.2 (d1 ▸ b.1) (by rw [d2, c1, (kit hz).2.2.2, b2, a1]; simp [V₂, V₁]) (by rw [d3, c2, (kit hz).2.2.1, b3, a2]; simp [V₂, n])
      (by rw [b.2.1]; rfl) d5 d6
    obtain ⟨r, hr, e⟩ := reach x₄.2 x₆ ⟨⟨x₄.1, mem_lawWith_seq.2 ⟨_, m₁, mem_lawWith_seq.2 ⟨_, m₂, mem_lawWith_seq.2 ⟨_, m₃, m₄⟩⟩⟩⟩, z, hz,
      mem_lawWith_seq.2 ⟨_, m₅, m₆⟩⟩
    have t₀ : r.2.tries (2, 0) = x₄.2.tries (2, 0) := by rw [e, b.2.2 _ (by simp), blocks_keep _ _ _ x₅ m₅, (kit hz).1]
    have a₀ : (r.2.tries (2, 0)).arc = 0 := t₀ ▸ funext fun i => (arc i).2.trans (sub_self _)
    refine ⟨r, hr, by rw [a₀]; exact hc msg₀ (by simp), fun i hi => ?_, _, (ends r hr).2.2.2 (e ▸ ps), e ▸ ps.2.2.2⟩
    have : r.2.low key (2, 0) c₀ i = 0 := by
      simp only [Vault.low, t₀, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, (arc i).1, ξ, if_pos hi]; ring
    rw [a₀, this]
    exact fun w => by have := w.1; simp at this

end MoulinCores
