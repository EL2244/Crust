import Common.Hops.Proof.Table
import Graupel.Turns.Crew.Proof.MasksBox
/-! # Graupel by turns: the game on random functions is the early world of the box -/
noncomputable section
namespace Graupel.Turns.Crew.Masks
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β Q : Type} {R : Q → Type}

/-! ## The box's cells among the game's cells -/
def place : Sealed.Cell (box F Z C) → Cells
  | .other (.inl c) => .inl c
  | .other (.inr n) => .inr (.inr n)
  | .piece c => .inr (.inl (.piece c))
  | .own x => ownAt x
  | .base k x => .inr (.inl (.base ⟨x.1, x.2, k⟩))
def cast' : (z : Sealed.Cell (box F Z C)) → (place z).Ans → z.Ans _
  | .other (.inl _) | .other (.inr _) | .piece _ | .own _ | .base .. => id
def route (z : Sealed.Cell (box F Z C)) : Here (z.Ans _) := cast' z <$> call (place z)
theorem place_inj : Injective (place (F := F) (Z := Z) (C := C)) := by
  rintro ((a | a) | a | ⟨a, a'⟩ | ⟨k, a, a'⟩) ((b | b) | b | ⟨b, b'⟩ | ⟨k', b, b'⟩) e <;> cases e <;> rfl
theorem lazy_route (p : Sealed.Code (box F Z C) Bool) :
    lazy Cells.dist (p.via route) (fun _ => none) = lazy (Sealed.Cell.dist _) p fun _ => none :=
  Moment.tables.1 _ _ _ _ Cells.Ans _ Cells.dist place cast' p place_inj (by rintro ((_ | _) | _ | _ | _) <;> exact PMF.map_id _)
variable (g : (c : Cells) → c.Ans)
def boxed (z : Sealed.Cell (box F Z C)) : z.Ans _ := cast' z (g (place z))
theorem fixed_route (p : Sealed.Code (box F Z C) β) : fixed g (p.via route) = fixed (boxed g) p := fixed_via g (fun _ => rfl) p
def pieceOf (c : Piece) : Key := g (.inr (.inl (.piece c)))
theorem fixed_look (ω x) : fixed (boxed g) (Sealed.look (box F Z C) ω x) = .pure ((box F Z C).key ω x (pieceOf g)) := by
  have all (l : List Piece) : fixed (boxed (F := F) (Z := Z) (C := C) g) (l.mapM fun c => (c, ·) <$>
      call (R := Sealed.Cell.Ans (box F Z C)) (Sealed.Cell.piece c)) = .pure (l.map fun c => (c, pieceOf g c)) := by
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.mapM_cons]; exact ((fixed_bind _ _ _).trans (by rw [ih, PMF.pure_bind]) : fixed _ (l.mapM _ >>= fun r => pure (_ :: r)) = _)
  rw [Sealed.look, fixed_map, all, PMF.pure_map]
  refine congrArg _ ((box_fits F Z C).reads ω x _ _ fun c m => ?_)
  generalize (box F Z C).needs ω x = l at m
  induction l with
  | nil => cases m
  | cons d l ih =>
    by_cases e : d = c
    · subst e; simp
    · simpa [e] using ih ((List.mem_cons.1 m).resolve_left fun u => e u.symm)

/-! ## Values at a fixed table -/
theorem fixed_each {n : ℕ} (a : (x : Q) → R x) {f : Fin n → Prog Q R β} {v : Fin n → β} (e : ∀ i, fixed a (f i) = .pure (v i)) :
    fixed a (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    rw [each, fixed_bind, e, PMF.pure_bind, fixed_bind, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg _ (Fin.cons_self_tail v)
theorem fixed_among (a : (x : Q) → R x) {r : (x : Call E ⊕ Extra) → Prog Q R (Two Call.Ans Extra.Ans x)} {D f} {v : Party → Key}
    (e : ∀ j, fixed a ((f j).via r) = .pure (v j)) : fixed a ((among D f).via r) = .pure (listed D v) := by
  rw [among, via_each]
  refine fixed_each a fun j => ?_
  rw [via_ite, listed]
  split_ifs
  · rw [Hop.via_map, fixed_map, e, PMF.pure_map]
  · rfl
theorem fixed_gate (named p view j k) : fixed g ((gateValue p view j k).via (answers F C named p)) =
    .pure (gateAt F C p (pieceOf g) view j k) := by
  rw [gateValue, via_call, gateAt]
  simp only [answers, routed, keyed]
  split_ifs <;> rfl
theorem fixed_approval (named p rid S μ j k) : fixed g ((approvalValue p rid S μ j k).via (answers F C named p)) =
    .pure (approvalAt F C p (pieceOf g) rid S μ j k) := by
  rw [approvalValue, via_call, approvalAt]
  simp only [answers, routed]
  split_ifs <;> rfl
theorem fixed_keys (named p x) : fixed g ((maskKeys p x).via (answers F C named p)) = .pure (keysAt F C p (pieceOf g) x) := by
  rw [maskKeys, Hop.via_bind, fixed_bind, fixed_among g (fixed_gate g named p _ · _), PMF.pure_bind, Hop.via_map, fixed_map,
    fixed_among g (fixed_approval g named p _ _ _ · _), PMF.pure_map]; rfl
def muAt (pk : PK) (msg : Bytes) : Bytes := take 64 (g (.inl (.inl (.H (take 64 (g (.inl (.inl (.H pk.encode)))) ++ msg)))))
theorem step_secrets (s : State E) (r x) : Leaves (·.2.secrets = s.secrets) (step Z s r x) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [step]
    split
    swap; · rfl
    split_ifs
    swap; · rfl
    iterate 5 refine leaves_bind (leaves_true _) fun _ _ => ?_
    rfl
  · rw [step]
    split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl, rfl]
  · exact Proof.Text.leaves_then (Proof.Text.leaves_via (old_secrets s r x) _) fun _ h => h
/-- The corrupt parties are logged, and each party keeps its first secrets. -/
def Steady (ω : Start F Z) (C : Finset Party) (w : Log (scheme F Z)) (s : Party → State E) : Prop :=
  (∀ i ∈ C, w.Corrupt i) ∧ ∀ i, (s i).secrets = ω.secrets i ∧ (ω.secrets i).id = i
theorem Steady.step {ω : Start F Z} {w s} (h : Steady ω C w s) (e) (i : Party) {t : State E} (same : t.secrets = (s i).secrets) :
    Steady ω C (w.add e) (update s i t) := ⟨fun j m => List.mem_cons_of_mem _ (h.1 j m), fun j => ⟨by
  by_cases e : j = i
  · subst e; rw [update_self, same, (h.2 j).1]
  · rw [update_of_ne e, (h.2 j).1], (h.2 j).2⟩⟩
theorem steady_start {Q : Type} {R : Q → Type} (a : (x : Q) → R x) (ora) :
    ∀ ω ∈ (fixed a (opening F Z C ora)).support, Steady ω C ω.2.log ω.2.state := fun ω m => by
  obtain ⟨⟨log, share, K, e⟩, -⟩ := mem_fixed (leaves_opening F Z C ora) a ω m
  exact ⟨fun i u => by rw [Log.Corrupt, log]; exact List.mem_map.2 ⟨i, mem_toList.2 u, rfl⟩,
    fun i => ⟨rfl, by rw [Start.secrets, e]⟩⟩
theorem below_of_eq {p p' : PMF β} {γ δ : Type} {f : β → γ} {f' : β → δ} {Rel : γ → δ → Prop} (e : p = p')
    (h : ∀ b ∈ p.support, Rel (f b) (f' b)) : Below' Rel (p.map f) (p'.map f') := fun G G' le => by
  rw [avg_map, avg_map, ← e]; exact avg_le_avg fun b m => le _ _ (h b m)

/-! ## The early world -/
def evalAt (ω : Start F Z) (x : Spot) : Opener := match (box F Z C).key ω x (pieceOf g) with
  | some k => g (.inr (.inl (.base ⟨x.1, x.2, k⟩)))
  | none => g (ownAt x)
def early (ω : Start F Z) : (c : Sealed.Call (box F Z C)) → c.Reply _
  | .other z => boxed g (.other z)
  | .piece c => pieceOf g c
  | .eval x => evalAt (C := C) g ω x
  | .ask k x => g (.inr (.inl (.base ⟨x.1, x.2, k⟩)))
  | .test k x => decide ((box F Z C).key ω x (pieceOf g) = some k)
theorem host_early (ω c s) : ∃ s', fixed (boxed g) (Sealed.host (box F Z C) false false ω c s) = .pure (early g ω c, s') := by
  rcases c with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · refine ⟨s, ?_⟩
    rw [Sealed.host, if_neg nofun, fixed_map, fixed_bind, fixed_look, PMF.pure_bind, early, evalAt]
    cases (box F Z C).key ω x (pieceOf g) <;> exact PMF.pure_map ..
  · exact ⟨s, by rw [Sealed.host, if_neg fun h => nomatch h.1]; rfl⟩
  · exact ⟨s, by rw [Sealed.host, if_neg (fun h => nomatch h.1), fixed_map, fixed_map, fixed_look, PMF.pure_map, PMF.pure_map, early]; congr⟩
def early' (ω : Start F Z) : (c : Ask F Z C) → c.Ans F Z C
  | .inl c => early g ω c
  | .inr (x, r) => xor r (evalAt (C := C) g ω x)
theorem answers_early (ω : Start F Z) (p x) (h : NoMask x) :
    fixed g (answers F C true p x) = fixed (early' g ω) (answersD (C := C) p x) := by
  rcases x with (z | y | ⟨j, y⟩) | q | ⟨j, y⟩
  · rfl
  · rfl
  · simp only [answers, answersD, routed, keyed]
    split_ifs
    · rfl
    rcases y with _ | _ | ⟨_, _, u, _⟩
    exacts [rfl, rfl, by cases u <;> rfl]
  · exact h.elim
  · simp only [answers, answersD, routed]
    split_ifs <;> rfl
theorem act_early {ω : Start F Z} {s : State E} (no : s.secrets.id ∉ C) (same : s.secrets = ω.secrets s.secrets.id) (r x) :
    fixed g ((step Z s r x).via (answers F C true s.secrets)) = fixed (early' g ω) (actD (C := C) r x s) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [actD, openD, step]
    cases s.run r <;> rcases s.batch rid with _ | _ | ⟨t, view, x, kept⟩ | _ <;> try rfl
    dsimp only
    split_ifs
    swap; · rfl
    simp only [Hop.via_bind, fixed_bind]
    rw [show fixed g ((old (digest shake s.secrets.table.pk msg)).via (answers F C true s.secrets)) =
      .pure (muAt g s.secrets.table.pk msg) from rfl, show fixed (early' g ω) (digest (fun y => oraD (C := C) (.inl (.H y)))
        s.secrets.table.pk msg) = .pure (muAt g s.secrets.table.pk msg) from rfl, PMF.pure_bind, PMF.pure_bind]
    rw [show ∀ y, fixed g ((old (hash y)).via (answers F C true s.secrets)) = .pure (F.hash y) from fun _ => rfl, PMF.pure_bind,
      fixed_keys, PMF.pure_bind, (noMask_among fun _ => noMask_gate ..).fixed_eq (answers_early g ω _)]
    refine congrArg _ (funext fun others => congrArg₂ _ ?_ rfl)
    rw [via_each]
    refine (fixed_each g (v := fun a => (if a ∈ I then kept a else none).map fun k => xor k.opener (evalAt (C := C) g ω
      (⟨F.hash (.request view I (code S ++ muAt g s.secrets.table.pk msg)), s.secrets.id, rid, t.signers, S, muAt g s.secrets.table.pk msg⟩, a)))
      fun a => ?_).trans (fixed_each _ fun a => ?_).symm
    · cases (if a ∈ I then kept a else none)
      · rfl
      · simp only [evalAt, if_neg no, ← same]; rfl
    · cases (if a ∈ I then kept a else none) <;> rfl
  · refine Only.fixed_eq (P := NoMask) ?_ (answers_early g ω _)
    rw [step]
    exact Only.ite ((noMask_old _).bind fun _ => (noMask_among fun _ => noMask_approval ..).map) trivial
  · exact Only.fixed_eq (P := NoMask) (noMask_old _).map (answers_early g ω _)
theorem start_eq : fixed (boxed (F := F) (Z := Z) (C := C) g) ((box F Z C).start.via fun z =>
    call (R := Sealed.Cell.Ans (box F Z C)) (Sealed.Cell.other z)) = fixed g (opening F Z C oraCell) := by
  rw [opening_via, opening, opening, fixed_map, fixed_map]
  exact congrArg _ ((only_true _).fixed_eq fun _ _ => rfl)
theorem fixed_play {I P σ γ : Type} {R' : P → Type} (a : (x : Q) → R x) (f : Prog Q R γ) (φ : γ → I × σ)
    (h : (x : P) → σ → Prog Q R (R' x × σ)) (l : α → σ → Prog Q R Bool) (A : I → Prog P R' α) : fixed a (play (φ <$> f) h l A) true =
      avg (fixed a f) fun y => fixed a ((A (φ y).1).serve h (φ y).2 >>= fun r => l r.1 r.2) true := by
  rw [play, fixed_bind, bind_true, fixed_map, avg_map]; rfl
theorem entry (aim : Aim F Z α) (A : Adversary F Z α) : (tabled F Z C aim true).chance A ≤
    (Sealed.game (box F Z C) false false).chance fun ω => (caller aim A ω).via down := by
  rw [Sealed.game, chance_on, ← lazy_route]
  refine (chance_on ..).trans_le ?_
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  rw [fixed_route]
  refine (fixed_play ..).trans_le (le_of_le_of_eq ?_ (fixed_play ..).symm)
  rw [start_eq]
  refine avg_le_avg fun ω m => ?_
  refine le_of_le_of_eq ?_ (congrArg (· true) ((fixed_replies (boxed g) (early g ω) (·.1 = ω) (fun c s e => ?_) _ _ rfl).trans
    (fixed_via (early g ω) (a := early' g ω) (fun | .inl _ => rfl | .inr _ => rfl) _))).symm
  swap
  · obtain ⟨s', u⟩ := host_early g ω c s.2
    exact ⟨(s.1, s'), by rw [fixed_map, e, u, PMF.pure_map], e⟩
  rw [caller]
  refine (fixed_run _ _ (fun a (c : Conf F Z × Unit) => verdict F Z aim a c.1.log) ..).trans_le (le_of_le_of_eq ?_ (fixed_run _ _ (fun a (c : Conf F Z × Unit) => verdictD aim a c.1.log) ..).symm)
  refine val_le_rel (fun c c' => c.1.log = c'.1.log ∧ c.1.state = c'.1.state ∧ Steady ω C c.1.log c.1.state) (fun a c c' h => ?_)
    (hosting_le F Z g (early' g ω) (fun w s _ s' _ => s = s' ∧ Steady ω C w s) (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl)
      (fun w s u s' u' z h => ?_) (fun w s u s' u' i r x h _ _ => ⟨h.1, fun j m => List.mem_cons_of_mem _ (h.2.1 j m), h.2.2⟩)
      fun w s u s' u' i r x y h ok _ => ?_) _ _ _ ⟨rfl, rfl, steady_start g _ ω m⟩
  · rw [← h.1, verdict, verdictD, fixed_map, fixed_map]
    refine (congrArg (fun p : PMF Prop => p.map (fun b => decide b) true) ?_).le
    exact (only_true _).fixed_eq fun _ _ => rfl
  · rw [fixed_map, fixed_map]
    exact below_of_eq (by cases z <;> rfl) fun _ _ => ⟨rfl, h⟩
  · obtain ⟨rfl, st⟩ := h
    have id : (s i).secrets.id = i := (st.2 i).1 ▸ (st.2 i).2
    rw [fixed_map, fixed_map]
    exact below_of_eq (act_early g (id.symm ▸ fun u => ok.1 (st.1 i u)) (id.symm ▸ (st.2 i).1) r y) fun b m =>
      ⟨rfl, rfl, st.step _ i (mem_fixed (Proof.Text.leaves_via (step_secrets (s i) r y) _) g b m)⟩
end Graupel.Turns.Crew.Masks
