import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsHost
import ExactSeeds.SlotBatch.Proof.Joined.RelabelReads
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
/-! The reads of the parties in runs. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.WholeCounts
open Classical Finset Function Common Suite Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front speaks closes)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet quiet_foldlM quiet_challenges)
open SeedEngine (Sets)
open SeedEngine.Setting (Call)
open Label (Open Stable Plain front_open leaves_map leaves_seq leaves_all leaves_mono)

variable {Γ : Profile} {G : Engine Γ}
/-- The request of the view names no more attempts than the cap. -/
def Short (u : G.Sight) : Prop := u.req.attempts.length ≤ G.most
theorem short_stable : Stable (Short (G := G)) := fun _ _ e _ h => by unfold Short at *; rwa [e]

section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {side : G.Side ρ Q R τ}
  {m : G.Mem ρ} {i : G.H}
/-- The ask is an act of party `i` in a run. -/
def Acting (i : G.H) : G.Ask ρ → Prop
  | .start j .. | .approved j .. | .reply j .. => j = i
  | _ => False
theorem front_short (o : Open Short (m.runs i)) {x : G.Ask ρ} (p : Acting i x ∨ Plain Short m i x) (y : τ) :
    Leaves (fun r => Open Short (r.2.1.runs i)) (front up oracle hash pk side (.inr x) (m, y)) := by
  obtain p | p := p
  swap
  · exact front_open _ _ _ _ short_stable o p y
  cases x with
  | start j r z =>
    by_cases l : r.attempts.length ≤ G.most
    · exact front_open _ _ _ _ short_stable o (x := .start j r z) ⟨p, fun _ => l⟩ y
    · simp only [front]
      rw [if_neg fun h => l h.1]
      exact o
  | approved j n z => exact front_open _ _ _ _ short_stable o (x := .approved j n z) p y
  | reply j n e z => exact front_open _ _ _ _ short_stable o (x := .reply j n e z) p y
  | _ => exact p.elim
theorem front_reads {o : Q → Bool} {γ : ℕ} (h₂ : ∀ z, (oracle z).Calls o 0) (h₃ : ∀ x, (hash x).Calls o 0)
    (rules : ∀ y x, (side.rules y x).Calls o 0) (macs : ∀ m i u x, Short u → (side.macs m i u x).Calls o γ)
    (sends : ∀ m i u l x, Short u → (side.sends m i u l x).Calls o γ)
    (admits : ∀ m i u y x, Short u → (side.admits m i u y x).Calls o γ)
    (passes : ∀ m i u y x, Short u → (side.passes m i u y x).Calls o γ) (op : Open Short (m.runs i)) {x : G.Ask ρ} (p : Acting i x)
    (y : τ) : (front up oracle hash pk side (.inr x) (m, y)).Calls o (γ + γ) := by
  have close (m i n x) : (closes side m i n x).Calls o γ := ((rules _ _).mono (Nat.zero_le _)).map
  have speak (m i n) {u} (s : Short u) (l x) : (speaks pk side m i n u l x).Calls o γ := (sends _ _ _ _ _ s).map
  cases x with
  | start j r z =>
    simp only [front]
    split
    · rename_i l
      have s (g) : Short (m.first r z g) := l.1
      refine quiet_bind (rules _ _) fun r => ?_
      split
      · exact quiet_bind (h₂ _) fun _ => (Prog.Calls.ite (macs _ _ _ _ (s _)).map (speak _ _ _ (s _) ..)).mono (Nat.le_add_left ..)
      · trivial
    · trivial
  | approved j n z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      exact (admits _ _ _ _ _ (op.get q)).bind fun r => .ite (quiet_bind (rules _ _) fun _ => speak _ _ _ (op.get q) ..) (close ..)
    · trivial
  | reply j n e z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      refine .ite (Prog.Calls.bind (a := γ) trivial fun r => ?_)
        (Prog.Calls.bind (a := γ) (by cases z; exacts [trivial, passes _ _ _ _ _ (op.get q)]) fun r => ?_) <;>
        exact .ite (close ..) (quiet_bind (h₂ _) fun _ => .ite (close ..) (quiet_bind (quiet_challenges h₃ _ _) fun _ =>
          quiet_bind (quiet_foldlM (fun _ _ => rules _ _) _ _) fun _ => .ite trivial
            (speak _ _ _ (short_stable.next (op.get q) _ _ _) ..)))
    · trivial
  | _ => exact p.elim
end Front

section Host
variable {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H}
/-- All open views are short. -/
def Brief (st : J.State) : Prop := ∀ i, Open Short (st.party i).sights
theorem Brief.put {st : J.State} (b : Brief st) (i : G.H) {salts books mind sights} (h : Open Short sights) :
    Brief (st.put i ⟨salts, books, mind, sights⟩) := fun j => by
  by_cases e : j = i
  · subst e; simpa [State.put] using h
  · simpa [State.put, e] using b j
theorem brief_host {a s streams} (x : J.Calls) {st : J.State} (b : Brief st) :
    Leaves (fun r => Brief r.2) (host H C a s streams x st) := by
  have act {i y} (p : Acting i y ∨ Plain Short (st.party i).mem i y) : Leaves (fun r => Brief r.2) (acts H C a s streams st i y) :=
    leaves_map.2 (leaves_mono (front_short (b i) p _) fun _ h => b.put i h)
  have fin (i n B out) : Leaves (fun r => Brief r.2) (ends H C a s st i n B out) :=
    leaves_seq.2 (leaves_all (fun _ => b.put i (b i)) _)
  have wait {c : Prop} [Decidable c] {y : Option J.Book} {k : J.Book → J.Code (J.Answer × J.State)}
      (hk : ∀ B, Leaves (fun r => Brief r.2) (k B)) :
      Leaves (fun r => Brief r.2) (if c then y.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split
    · cases y
      exacts [b, hk _]
    · exact b
  rcases x with (z | z) | x
  · exact leaves_map.2 (leaves_all (fun _ => b) _)
  · exact leaves_map.2 (leaves_all (fun _ => b) _)
  cases x <;> simp only [Setup.host]
  case fix =>
    split
    exacts [leaves_map.2 (leaves_all (fun _ => b) _), b]
  case draw i => exact leaves_seq.2 (leaves_all (fun o => by cases o; exacts [b, b.put i (b i)]) _)
  case start i x =>
    cases J.request x _ _
    · exact b
    · refine leaves_seq.2 (leaves_all (fun o => ?_) _)
      split
      · exact leaves_seq.2 (leaves_all (fun o => by rcases o with _ | ⟨_, _⟩; exacts [b, b.put i (b i)]) _)
      · exact b
  case join => exact wait fun B => leaves_seq.2 (leaves_all (fun o => by cases o; exacts [fin .., b, b]) _)
  case round => exact wait fun B => leaves_seq.2 (leaves_all (fun o => by cases o; exacts [fin .., b, b]) _)
  case verdict => exact wait fun B => leaves_seq.2 (leaves_all (fun _ => leaves_seq.2 (leaves_all (fun _ => fin ..) _)) _)
  case fail => exact wait fun B => fin ..
  case approve => exact act (.inr trivial)
  case run i r =>
    cases own _ r
    · exact b
    · simp only [Option.elim]
      split_ifs
      exacts [act (.inl rfl), b]
  case approved => exact act (.inl rfl)
  case reply => exact act (.inl rfl)
  case closeRun => exact act (.inr rfl)
  case closeAttempt i x => cases item _ x; exacts [b, act (.inr trivial)]
  case drop i k x => cases item _ x; exacts [b, act (.inr trivial)]
  case restart => exact act (.inr rfl)

variable {Q : Type} {R : Q → Type} {lift : (y : J.E.Call ⊕ G.Hash) → Prog Q R (Two (Call.Ans J.E) Engine.Hash.Ans y)}
  {pk : Online.Key} {key : G.H → G.Wires} {read : J.State → G.H → G.Sight → Prog Q R G.Streams}
/-- The three acts of a run. -/
def isAct : J.Calls → Bool
  | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => true
  | _ => false
theorem isAct_cases {x : J.Calls} (h : isAct x = true) :
    (∃ i r, x = .inr (.run i r)) ∨ (∃ i n y, x = .inr (.approved i n y)) ∨ ∃ i n e y, x = .inr (.reply i n e y) := by
  rcases x with (z | z) | x
  · cases h
  · cases h
  cases x <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr (.inl ⟨_, _, _, rfl⟩) | exact .inr (.inr ⟨_, _, _, _, rfl⟩) | cases h
theorem quiet_of_none {Q' α : Type} {R' : Q' → Type} {o : Q → Bool} {p : Prog Q' R' α} (h : p.Calls (fun _ => true) 0)
    (g : (x : Q') → Prog Q R (R' x)) : (p.via g).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact absurd h.1 (by simp)
theorem hostOn_other {x : J.Calls} (h : isAct x = false) (st : J.State) : hostOn lift H C pk key read x st =
    (host H C pk.1 (standIn pk.2) (fun _ _ => Classical.arbitrary _) x st).via lift := by
  rcases x with (z | z) | x
  exacts [rfl, rfl, by cases x <;> first | rfl | cases h]
theorem brief_hostOn (x : J.Calls) {st : J.State} (b : Brief st) : Leaves (fun r => Brief r.2) (hostOn lift H C pk key read x st) := by
  cases h : isAct x
  · exact hostOn_other h st ▸ Guess.leaves_via (brief_host x b) _
  obtain ⟨i, r, rfl⟩ | ⟨i, n, y, rfl⟩ | ⟨i, n, e, y, rfl⟩ := isAct_cases h <;> simp only [hostOn]
  · cases own _ r
    · exact b
    · simp only [Option.elim]
      split_ifs
      exacts [leaves_map.2 (leaves_mono (front_short (b i) (.inl (by exact rfl)) _) fun _ h => b.put i h), b]
  all_goals exact leaves_map.2 (leaves_mono (front_short (b i) (.inl (by exact rfl)) _) fun _ h => b.put i h)
/-- An act of a run reads at most twice, and calls the engine never. -/
theorem calls_act {o : Q → Bool} {γ : ℕ} (ho : ∀ z, (lift (.inr z)).Calls o 0) (hr : ∀ st i u, Short u → (read st i u).Calls o γ)
    {x : J.Calls} (h : isAct x = true) {st : J.State} (b : Brief st) : (hostOn lift H C pk key read x st).Calls o (γ + γ) := by
  have act (i) {y : G.Ask noRule} (p : Acting i y) : (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => lift (.inr z))
      (fun z => pure (H z)) pk (sideOn lift H C pk key read st i) (.inr y) ((st.party i).mem, (st.party i).mind)).Calls o (γ + γ) :=
    front_reads (hash := fun z => pure (H z)) ho (fun _ => trivial) (fun _ _ => quiet_of_none (quiet_rules ..) _)
      (fun _ _ _ _ s => (hr _ _ _ s).map) (fun _ _ _ _ _ s => (hr _ _ _ s).map) (fun _ _ _ _ _ s => (hr _ _ _ s).map)
      (fun _ _ _ _ _ s => (hr _ _ _ s).map) (b i) p _
  obtain ⟨i, r, rfl⟩ | ⟨i, n, y, rfl⟩ | ⟨i, n, e, y, rfl⟩ := isAct_cases h <;> simp only [hostOn]
  · cases own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [(act i (by exact rfl)).map, trivial]
  all_goals exact (act i (by exact rfl)).map
end Host

/-- The labels that a party needs on a short view, with seeds of the sets in `𝒰` only. -/
theorem card_wanted {J : Setup Γ G} (books : List J.Book) (j : G.H) {u : G.Sight} (s : Short u) (𝒰 : Finset (Sets G.H Γ.f)) :
    #{l : Use G | Use.Wanted books j u l ∧ ∀ x U, l = .seed x U → U ∈ 𝒰} ≤ G.most * #𝒰 + 4 * Γ.N ^ 3 + #G.family := by
  let f : (Fin G.most × 𝒰) ⊕ (G.H × G.H) ⊕ (G.H × G.H × G.H) ⊕ (G.H × G.H) ⊕ G.family → Use G
    | .inl (a, U) => .seed (((byDigest books (u.seen a).tag.1).bind (books[·]?)).elim (u.seen a).tag.1 (J.digest ·.rid),
        (u.seen a).tag.2) U.1
    | .inr (.inl (a, b)) => .pad (u.round + 1 : ℕ) u.g s(a, b)
    | .inr (.inr (.inl (v, a, b))) => .verdict u.g v s(a, b)
    | .inr (.inr (.inr (.inl (a, b)))) => .mac u.g a b
    | .inr (.inr (.inr (.inr B))) => .cover (u.round + 1 : ℕ) u.g B.1
  have n : 1 ≤ Γ.N := Nat.one_le_iff_ne_zero.2 j.pos.ne'
  refine (card_le_card (t := univ.image f) fun l hl => ?_).trans (card_image_le.trans ?_)
  · obtain ⟨w, h⟩ := (mem_filter.1 hl).2
    refine mem_image.2 ?_
    cases l with
    | seed x U =>
      obtain ⟨-, a, l, e, e'⟩ := w
      exact ⟨.inl (⟨a, l.trans_le s⟩, ⟨U, h _ _ rfl⟩), mem_univ _, congrArg (Use.seed · U) (Prod.ext e'.symm e.symm)⟩
    | pad r g a =>
      obtain ⟨-, -, rfl, rfl⟩ := w
      induction a using Sym2.ind with | _ a b => exact ⟨.inr (.inl (a, b)), mem_univ _, rfl⟩
    | verdict g v a =>
      obtain ⟨-, -, rfl⟩ := w
      induction a using Sym2.ind with | _ a b => exact ⟨.inr (.inr (.inl (v, a, b))), mem_univ _, rfl⟩
    | mac g a b =>
      obtain ⟨-, -, rfl⟩ := w
      exact ⟨.inr (.inr (.inr (.inl (a, b)))), mem_univ _, rfl⟩
    | cover r g B =>
      obtain ⟨-, b, rfl, rfl⟩ := w
      exact ⟨.inr (.inr (.inr (.inr ⟨B, b⟩))), mem_univ _, rfl⟩
  · simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have : Γ.N * Γ.N ≤ Γ.N ^ 3 := by calc Γ.N * Γ.N = Γ.N * Γ.N * 1 := (Nat.mul_one _).symm
      _ ≤ Γ.N * Γ.N * Γ.N := Nat.mul_le_mul_left _ n
      _ = _ := by ring
    have e : Γ.N * (Γ.N * Γ.N) = Γ.N ^ 3 := by ring
    omega

theorem calls_foldlM {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : β → α → Prog Q R β} {w : α → Bool}
    (hf : ∀ b a, (f b a).Calls o (w a).toNat) (l : List α) (b : β) : (l.foldlM f b).Calls o (l.countP w) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih =>
    refine ((hf b a).bind ih).mono ?_
    rw [List.countP_cons]
    cases w a <;> simp [add_comm]
variable {S : Suite Γ G}
theorem calls_gathers (kid : S.Kid) (o : Needs kid → Bool) (st : kid.J.State) (i : G.H) (u : G.Sight) :
    (gathers kid st i u).Calls o #{l : Use G | Use.Wanted (st.party i).books i u l ∧ o (.inr (i, l))} := by
  refine (calls_foldlM (w := fun l => o (.inr (i, l))) (fun _ _ => (Prog.Calls.call _).map) _ _).map.mono (le_of_eq ?_)
  have key (s : Finset (Use G)) (f : Use G → Bool) : s.toList.countP f = #{u ∈ s | f u} := by
    rw [card_def, filter_val, ← Multiset.countP_eq_card_filter, ← coe_toList s, Multiset.coe_countP]
    simp
  rw [key, filter_filter]
/-- Reads that a mark counts only at seeds of the sets in `𝒰`. -/
theorem gathers_le (kid : S.Kid) {o : Needs kid → Bool} (𝒰 : Finset (Sets G.H Γ.f))
    (ho : ∀ i x U, o (.inr (i, .seed x U)) → U ∈ 𝒰) (st : kid.J.State) (i : G.H) {u : G.Sight} (s : Short u) :
    (gathers kid st i u).Calls o (G.most * #𝒰 + 4 * Γ.N ^ 3 + #G.family) :=
  (calls_gathers kid o st i u).mono ((card_le_card fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1,
    fun x U e => ho i x U (e ▸ (mem_filter.1 hl).2.2)⟩).trans (card_wanted _ i s 𝒰))
variable {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid} {key : G.H → G.Wires}
theorem asking_eq (x : kid.J.Calls) (st) : (∃ a b c, x = .inr (.fix a b c)) ∨ asking H C kid key x st =
    hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st := by
  rcases x with (z | z) | x
  exacts [.inr rfl, .inr rfl, by cases x <;> first | exact .inr rfl | exact .inl ⟨_, _, _, rfl⟩]
theorem brief_asking (x : kid.J.Calls) {st : kid.J.State} (b : Brief st) : Leaves (fun r => Brief r.2) (asking H C kid key x st) := by
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · simp only [asking]
    exact brief_hostOn (H := H) (C := C) (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (pk := kid.pk) (key := key)
      (read := gathers kid) (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0)) b
  · exact e ▸ brief_hostOn x b
/-- The reads of labels of runs in one call under a key. -/
theorem reads_asking {o : Needs kid → Bool} (hl : ∀ c, o (.inl c) = false) (𝒰 : Finset (Sets G.H Γ.f))
    (ho : ∀ i x U, o (.inr (i, .seed x U)) → U ∈ 𝒰) (x : kid.J.Calls) {st : kid.J.State} (b : Brief st) :
    (asking H C kid key x st).Calls o (2 * (G.most * #𝒰 + 4 * Γ.N ^ 3 + #G.family) * (isAct x).toNat) := by
  have other {x : kid.J.Calls} (h : isAct x = false) :
      (hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) x st).Calls o 0 :=
    hostOn_other h st ▸ KeyCounts.quiet_via (fun c => Prog.Calls.call_zero (hl c) _) _
  obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) x st
  · exact other (x := .inr (.fix _ _ _)) rfl
  rw [e]
  cases h : isAct x
  · exact other h
  · exact (calls_act (fun _ => Prog.Calls.call_zero (hl _) _) (fun st i _ s => gathers_le kid 𝒰 ho st i s) h b).mono (by simp [two_mul])
end ExactSeeds.SlotBatch.Joined.Proof.WholeCounts
