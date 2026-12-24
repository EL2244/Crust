import Block.Requests.Proof.Wide
/-! # The game with lists, the reduction's notes and the game with single attempts -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {i n : ℕ}

/-- Party `j` took the request in its run `n`, on the batch `t`. -/
def Took (w : Log (lists Q)) (nm : Names) (j n : ℕ) (o : Order) (t : Task) : Prop := ∃ h S old z N,
  w.Started j n (.sign ⟨h, S, o.msg, .inr (o.sid, o.list)⟩) ∧ w.Noted j n (.release []) ∧ t = .batch old (hold h) S z ∧ nm o.sid = some (t, N)
theorem Took.add {w : Log (lists Q)} {nm j k o t x y z} (h : Took w nm j k o t) : Took (w.add (.step i n x y z)) nm j k o t :=
  let ⟨h, S, old, z, N, a, b, c⟩ := h; ⟨h, S, old, z, N, started_add.2 (.inl a), noted_add.2 (.inl b), c⟩
def listed (P : Command τ' → Prop) : Set (ℕ × Slot) := {y | ∃ h S msg l, y.2 ∈ l ∧ P (.sign ⟨h, S, msg, .inr (y.1, l)⟩)}
structure Tie (bad : ℕ → Prop) (w : Config (lists Q)) (u : Seen Q) (r : Config (scheme Q)) : Prop where
  log : u.log = w.log
  corrupt : w.log.Corrupt = bad
  rcorrupt : r.log.Corrupt = bad
  state : ∀ i, (w.state i).1 = r.state i
  orders : ∀ i, (w.state i).2 = u.orders i
  prep : w.shared.1 = r.shared.1
  wide : Wide w.shared.2 r.shared.2
  heads : u.board.heads = w.shared.2.heads
  rheads : r.shared.2.heads = []
  copy : ∀ ρ S j, u.board.sent (.inr ρ, S) j = (w.shared.2.sent (.inr ρ, S) j).map fun _ => 0
  blank : ∀ p S j, u.board.sent (.inl p, S) j = none
  uncounted : ∀ ρ S j, w.shared.2.counted (.inr ρ, S) j = none ∧ u.board.counted (.inr ρ, S) j = none
  spent : ∀ i sid a, (i, sid, a) ∈ u.spent ↔ (sid, a) ∈ (r.state i).spent
  known : ∀ i, Known r.shared.1.1.named i (r.state i)
  off : ∀ i n, Offline ((r.state i).runs (run n none))
  live : ∀ i n (a : Slot), (r.state i).runs (run n a) ≠ none →
    ∃ o, u.orders i n = some o ∧ a ∈ o.list ∧ Ahead o a ((r.state i).runs (run n a)) ∧ (o.sid, a) ∈ (r.state i).spent
  alone : ∀ i n n' (a : Slot) o o', u.orders i n = some o → u.orders i n' = some o' → o.sid = o'.sid → (r.state i).runs (run n a) ≠ none →
    (r.state i).runs (run n' a) ≠ none → n = n'
  wrote : ∀ i (p : rounds.At) a msg, r.shared.2.sent p i ≠ none → p.1.attempt = some (a, msg) → (p.1.sid, a) ∈ (r.state i).spent ∧
    ∀ n o, u.orders i n = some o → o.sid = p.1.sid → (r.state i).runs (run n a) ≠ none → p.1.view.length ≤ o.view.length + 1
  ordered : ∀ i n o, u.orders i n = some o → ∃ t, Took w.log r.shared.1.1.named i n o t
  joint : ∀ ρ S j x, w.shared.2.sent (.inr ρ, S) j = some x → S = ρ.task.S ∧ (∃ n, Took w.log r.shared.1.1.named j n ρ.order ρ.task) ∧ x.1 = 0 ∧
    (∀ a, a ∉ ρ.alive → x.2 a = 0) ∧ ∀ a ∈ ρ.alive, a ∈ ρ.order.list ∧ r.shared.2.sent (ρ.single a) j = some (x.2 a)
  started : ∀ i k c, r.log.Started i k c → ∃ n, (k = run n none ∧ ∃ c', w.log.Started i n c' ∧ plain c' = some c) ∨ ∃ a h S msg sid l,
    k = run n (some a) ∧ a ∈ l ∧ c = .sign ⟨hold h, S, msg, .attempt sid a⟩ ∧ w.log.Started i n (.sign ⟨h, S, msg, .inr (sid, l)⟩)
  back : ∀ i n c' c, w.log.Started i n c' → plain c' = some c → r.log.Started i (run n none) c
  keys : ∀ i n y, w.log.Noted i n (.key y) ↔ r.log.Noted i (run n none) (.key y)
  cap : (listed fun c => ∃ i n, w.log.Started i n c).encard ≤ Q.attempts
  once : ∀ i n c c', w.log.Started i n c → w.log.Started i n c' → c = c'
  signer : ∀ i n y, w.log.Noted i n (.release y) → ∃ q, w.log.Started i n (.sign q) ∧ i ∈ q.signers
  begun : ∀ i n, ((r.state i).runs (run n none) ≠ none ∨ ∃ y, w.log.Noted i n (.key y)) → ∃ c' c, w.log.Started i n c' ∧ plain c' = some c
variable {w : Config (lists Q)} {u : Seen Q} {r r' : Config (scheme Q)} {X : Command τ' ⊕ In ⊕ Reply}
abbrev Guard (w : Log (lists Q)) (i n : ℕ) (X : Command τ' ⊕ In ⊕ Reply) : Prop :=
  ¬ w.Corrupt i ∧ (model' Q).allows w i n X ∧ (X.isLeft → ∀ c, ¬ w.Started i n c)
theorem plain_sign {c' c} (h : plain c' = some c) (q) : c ≠ .sign q := by
  rintro rfl; unfold plain at h; split at h <;> cases h
theorem Tie.attempts (H : Tie bad w u r) {P : Command τ → Prop} {P' : Command τ' → Prop}
    (h : ∀ h S msg sid a, P (.sign ⟨h, S, msg, .attempt sid a⟩) → (sid, a) ∈ listed P') :
    (attempts fun c => P c ∨ ∃ i n, r.log.Started i n c) ⊆ listed fun c => P' c ∨ ∃ i n, w.log.Started i n c := by
  rintro ⟨sid, a⟩ ⟨hd, S, msg, e | ⟨j, k, e⟩⟩
  · obtain ⟨h, S, m, l, b, c⟩ := h _ _ _ _ _ e; exact ⟨h, S, m, l, b, .inl c⟩
  · obtain ⟨n, ⟨-, _, -, c⟩ | ⟨_, h, _, _, _, l, -, b, c, d⟩⟩ := H.started _ _ _ e
    · exact (plain_sign c _ rfl).elim
    · cases c; exact ⟨h, _, _, l, b, .inr ⟨j, n, d⟩⟩
/-- What every step does to the log. -/
theorem Tie.logged (H : Tie bad w u r) (g : Guard w.log i n X) (out notes) : let l := w.log.add (.step i n X out notes)
    (listed fun c => ∃ i n, l.Started i n c).encard ≤ Q.attempts ∧ ∀ i n c c', l.Started i n c → l.Started i n c' → c = c' := by
  refine ⟨le_trans (Set.encard_le_encard ?_) g.2.1, fun j k c c' a a' => ?_⟩
  · rintro y ⟨h, S, m, l, b, j, k, c⟩
    exact ⟨h, S, m, l, b, (started_add.1 c).symm.imp (·.2.2) fun c => ⟨j, k, c⟩⟩
  · rcases started_add.1 a with b | ⟨rfl, rfl, b⟩ <;> rcases started_add.1 a' with b' | ⟨h₁, h₂, b'⟩
    · exact H.once _ _ _ _ b b'
    · subst h₁ h₂; exact (g.2.2 (b' ▸ rfl) _ b).elim
    · exact (g.2.2 (b ▸ rfl) _ b').elim
    · exact Sum.inl.inj (b.symm.trans b')
/-- A step that does nothing. -/
theorem Tie.idle (H : Tie bad w u r) (g : Guard w.log i n X) (h : ∀ c, X = .inl c → plain c = none) :
    Tie bad ⟨w.log.add (.step i n X none []), update w.state i (w.state i), w.shared⟩ { u with log := u.log.add (.step i n X none []) } r := by
  rw [update_eq_self]
  exact { H with
    log := by rw [H.log]
    corrupt := corrupt_add.trans H.corrupt
    ordered := fun j k o a => (H.ordered j k o a).imp fun _ => .add
    joint := fun ρ S j x a => let b := H.joint ρ S j x a; ⟨b.1, b.2.1.imp fun _ => .add, b.2.2⟩
    started := fun j k c a => (H.started j k c a).imp fun _ => .imp (.imp_right (.imp fun _ => .imp_left fun a => started_add.2 (.inl a)))
      fun ⟨a, h, S, m, s, l, b⟩ => ⟨a, h, S, m, s, l, b.1, b.2.1, b.2.2.1, started_add.2 (.inl b.2.2.2)⟩
    back := fun j k c' c a b => H.back j k c' c ((started_add.1 a).resolve_right fun e => nomatch (h _ e.2.2).symm.trans b) b
    keys := fun j k y => noted_add.trans ((or_iff_left fun e => nomatch e.2.2).trans (H.keys j k y))
    begun := fun j k a => (H.begun j k (a.imp_right (.imp fun _ a => (noted_add.1 a).resolve_right fun e => List.not_mem_nil e.2.2))).imp fun _ =>
      .imp fun _ => .imp_left fun a => started_add.2 (.inl a)
    cap := (H.logged g _ _).1
    once := (H.logged g _ _).2
    signer := fun j k y a => (H.signer j k y ((noted_add.1 a).resolve_right fun e => nomatch e.2.2)).imp fun _ => .imp_left fun a => started_add.2 (.inl a) }
/-- A step outside the requests. -/
theorem Tie.aside (H : Tie bad w u r) (g : Guard w.log i n X) {x} (hx : (∃ c' c, X = .inl c' ∧ plain c' = some c ∧ x = .inl c) ∨ ∃ y, X = .inr (.inl y) ∧ x = .inr y)
    {ρ : Res} {z' : World'} {z : World Pair} (K : Kept r.shared.1.1.named i (run n none) (r.state i) ρ.2) (B : Beside r.shared.1.1.named w.shared r.shared z' z)
    (hq : x.isRight → (r.state i).runs (run n none) = none → ρ = ((none, []), r.state i)) :
    Tie bad ⟨w.log.add (.step i n X ρ.1.1 (ρ.1.2.filterMap note)), update w.state i (ρ.2, (w.state i).2), z'⟩
      ⟨u.log.add (.step i n X ρ.1.1 (ρ.1.2.filterMap note)), u.orders, u.spent, { u.board with heads := u.board.heads ++ z.2.heads.map (widen id) }⟩
      ⟨r.log.add (.step i (run n none) x ρ.1.1 ρ.1.2), update r.state i ρ.2, z.1, { z.2 with heads := [] }⟩ := by
  obtain ⟨e, nm, W, ⟨s', s⟩, hd⟩ := B
  have runs (j k) (a : Slot) : (update r.state i ρ.2 j).runs (run k a) = (r.state j).runs (run k a) := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact K.runs _ fun e => nomatch (run_inj e).2
    · rw [update_of_ne c]
  have sp (j) : (update r.state i ρ.2 j).spent = (r.state j).spent := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact K.spent
    · rw [update_of_ne c]
  have key (y) : Note.key y ∈ ρ.1.2.filterMap note ↔ .key y ∈ ρ.1.2 :=
    List.mem_filterMap.trans ⟨by rintro ⟨_ | _ | _ | _ | _ | _ | _, a, ⟨⟩⟩; exact a, fun a => ⟨_, a, rfl⟩⟩
  exact {
    log := by rw [H.log]
    corrupt := corrupt_add.trans H.corrupt
    rcorrupt := corrupt_add.trans H.rcorrupt
    state := fun j => by by_cases c : j = i <;> simp [c, H.state]
    orders := fun j => by by_cases c : j = i <;> simp [c, H.orders]
    prep := e
    wide := ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩
    heads := by rw [hd, H.heads]
    rheads := rfl
    copy := fun p S j => by rw [(s' p S).1]; exact H.copy p S j
    blank := H.blank
    uncounted := fun p S j => by rw [(s' p S).2]; exact H.uncounted p S j
    spent := fun j => by simp only [sp]; exact H.spent j
    known := fun j => by
      show Known z.1.1.named j (update r.state i ρ.2 j); rw [nm]
      by_cases c : j = i
      exacts [by subst c; rw [update_self]; exact K.known, by rw [update_of_ne c]; exact H.known j]
    off := fun j k => by
      show Offline ((update r.state i ρ.2 j).runs _)
      by_cases c : j = i
      swap; · rw [update_of_ne c]; exact H.off j k
      subst c; rw [update_self]
      by_cases c : k = n
      exacts [c ▸ K.off, by rw [K.runs _ fun e => c (run_inj e).1]; exact H.off j k]
    live := fun j k a => by simp only [runs, sp]; exact H.live j k a
    alone := fun j => by simp only [runs]; exact H.alone j
    wrote := fun j p a msg b c => by simp only [runs, sp]; exact H.wrote j p a msg (s p (c ▸ nofun) ▸ b) c
    ordered := fun j k o a => (H.ordered j k o a).imp fun _ b => nm ▸ b.add
    joint := fun p S j y a => by
      have b := H.joint p S j y ((s' p S).1 ▸ a)
      exact ⟨b.1, b.2.1.imp fun _ b => nm ▸ b.add, b.2.2.1, b.2.2.2.1, fun a c => ⟨(b.2.2.2.2 a c).1, (congrFun (s (p.single a) (Option.some_ne_none _)) j).trans (b.2.2.2.2 a c).2⟩⟩
    started := fun j k c a => by
      rcases started_add.1 a with a | ⟨rfl, rfl, a'⟩
      · exact (H.started j k c a).imp fun _ => .imp (.imp_right (.imp fun _ => .imp_left fun a => started_add.2 (.inl a)))
          fun ⟨a, h, S, m, s, l, b⟩ => ⟨a, h, S, m, s, l, b.1, b.2.1, b.2.2.1, started_add.2 (.inl b.2.2.2)⟩
      · obtain ⟨c', _, b, d, rfl⟩ | ⟨_, _, rfl⟩ := hx <;> cases a'
        exact ⟨n, .inl ⟨rfl, c', started_add.2 (.inr ⟨rfl, rfl, b⟩), d⟩⟩
    back := fun j k c' c a b => started_add.2 ((started_add.1 a).imp (H.back j k c' c · b) fun ⟨a₁, a₂, a₃⟩ => ⟨a₁, a₂ ▸ rfl, by
      obtain ⟨_, _, rfl, d, rfl⟩ | ⟨_, rfl, _⟩ := hx <;> cases a₃
      cases d.symm.trans b; rfl⟩)
    keys := fun j k y => noted_add.trans ((or_congr (H.keys j k y) (and_congr_right' (and_congr
      ⟨fun e => e ▸ rfl, fun e => (run_inj e).1⟩ (key y)))).trans noted_add.symm)
    begun := fun j k a => by
      have old (a) := (H.begun j k a).imp fun _ => Exists.imp fun _ => And.imp_left fun a => (started_add (i := i) (n := n) (x := X) (o := ρ.1.1)
        (notes := ρ.1.2.filterMap note)).2 (.inl a)
      by_cases c : j = i ∧ k = n
      · obtain ⟨rfl, rfl⟩ := c
        obtain ⟨c', c, rfl, d, -⟩ | ⟨_, -, rfl⟩ := hx
        · exact ⟨c', c, started_add.2 (.inr ⟨rfl, rfl, rfl⟩), d⟩
        by_cases e : (r.state j).runs (run k none) = none
        swap; · exact old (.inl e)
        cases hq rfl e
        exact old (a.imp (by simpa using ·) (.imp fun _ a => (noted_add.1 a).resolve_right fun e => List.not_mem_nil e.2.2))
      · refine old (a.imp (fun a => ?_) (.imp fun _ a => (noted_add.1 a).resolve_right fun e => c ⟨e.1, e.2.1⟩))
        by_cases d : j = i
        · subst d; simp only [update_self] at a; rwa [K.runs _ fun e => c ⟨rfl, (run_inj e).1⟩] at a
        · simpa only [update_of_ne d] using a
    cap := (H.logged g _ _).1
    once := (H.logged g _ _).2
    signer := fun j k y a => (H.signer j k y ((noted_add.1 a).resolve_right fun e => by
      obtain ⟨_ | _ | _ | _ | _ | _ | _, -, ⟨⟩⟩ := List.mem_filterMap.1 e.2.2)).imp fun _ => .imp_left fun a => started_add.2 (.inl a) }
end Block.Requests
