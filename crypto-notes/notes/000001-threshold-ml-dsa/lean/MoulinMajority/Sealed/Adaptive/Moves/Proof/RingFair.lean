import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Proof.RingFair
/-! # The service is a fair caller of the KEM, and counts its reads -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
namespace Fairness
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.OnBytes (RingCall tails)
open MoulinMajority.Adaptive.OnBytes.Linking.Over (onRing countRing fair_of calls_of)
open MoulinMajority.Linking.Fairly (Mon Obeys obeys_run idle obeys_idle)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β γ M : Type} {W : Gear G}

/-- The code makes no call of the KEM, and its values meet P. -/
def Aside : Rings G β → (β → Prop) → Prop
  | .ret a, P => P a
  | .draw _ k, P => ∀ b, Aside (k b) P
  | .ask (.inl _) _, _ => False
  | .ask (.inr _) k, P => ∀ r, Aside (k r) P
abbrev Quiet (p : Rings G β) : Prop := Aside p fun _ => True
theorem Aside.obeys {w : Mon M (RingCall.Reply (G := G))} {m : M} {p : Rings G β} {P} {S : β → M → Prop} (h : Aside p P) (u : ∀ a, P a → S a m) :
    Obeys (w.side _) m p S := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [h.elim, ⟨trivial, fun r _ => ih r (h r)⟩]
theorem Aside.bind {p : Rings G β} {f : β → Rings G γ} {P S} (h : Aside p P) (u : ∀ a, P a → Aside (f a) S) : Aside (p >>= f) S := by
  show Aside (p.bind f) S
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | x; exacts [h.elim, fun r => ih r (h r)]
theorem Aside.map {p : Rings G β} {f : β → γ} {P} {S : γ → Prop} (h : Aside p P) (u : ∀ a, P a → S (f a)) : Aside (f <$> p) S := h.bind u
theorem quiet_mapM {A : Type} {f : A → Rings G β} (h : ∀ a, Quiet (f a)) (l : List A) : Quiet (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ => ih.bind fun _ _ => trivial
theorem quiet_rd (c : Cell G) : Quiet (Rung.rd c) := fun _ => trivial
theorem quiet_rx (c : Extra G) : Quiet (Rung.rx c) := fun _ => trivial
theorem quiet_spare (R) (u : Keyed G) : Quiet (Rung.spare R u) := by cases u <;> exact quiet_rx _
theorem quiet_vault (K : Vault G) {rd : (c : Cell G) → Rings G c.Ans} {rest : (x : Spot G) → Rings G x.Ans} (h : ∀ c, Quiet (rd c))
    (h' : ∀ x, Quiet (rest x)) (x : Spot G) : Quiet (Vault.ask K rd rest x) := by
  cases x with
  | draw y s => simp only [Vault.ask]; cases List.find? _ K.fallen; exacts [h' _, h _]
  | nonce y i n | secret y i n | seeds y i n =>
    simp only [Vault.ask]; cases List.find? _ K.draws
    · exact h' _
    · simp only [Option.elim_some]; split_ifs <;> exact h _
  | _ => exact h' _
variable (s : Rung G)
theorem quiet_ask (x : Spot G) : Quiet (s.ask x) := by
  refine quiet_vault _ quiet_rd (fun x => ?_) x
  cases x with
  | keyed y u => dsimp only; cases Vault.spare s.vault y; exacts [quiet_rd _, by cases u <;> exact quiet_rx _]
  | _ => exact quiet_rd _
theorem quiet_pad (y rid n) : Quiet (s.more (.pad y rid n)) := by rw [Rung.more]; cases Vault.spare s.vault y <;> exact quiet_rx _
theorem quiet_under (i j o R u) : Quiet (s.under i j o R u) := by cases o; exacts [quiet_spare R u, by cases u <;> exact quiet_ask s (.keyed ..)]
theorem quiet_answering (i : Party G) (κ : Ring G) (x : Want G) : Quiet (answering i κ Rung.ora s.ask Rung.rd (fun j => s.under i j (κ j) κ.new) x) := by
  have one (j u) := quiet_under s i j (κ j) κ.new u
  cases x with
  | ora => exact fun _ => trivial
  | hash => exact quiet_ask s _
  | pub => exact (quiet_ask s _).map fun _ _ => trivial
  | nonce | seeds => exact quiet_rd _
  | runKey | tag => exact one ..
  | check | expects => exact (one ..).map fun _ _ => trivial
  | due v => exact (quiet_mapM (fun j => one j (.mark .view j i v)) _).map fun _ _ => trivial
  | close l v S last m =>
    refine (quiet_mapM (fun j => one j (.mark l i j v)) _).bind fun _ _ => (quiet_mapM (fun j => one j (.mark l j i v)) _).bind fun _ _ => ?_
    cases last
    · exact (quiet_ask s _).bind fun _ _ => trivial
    · exact (quiet_mapM (fun y : Party G × Mark => quiet_ask s (.markHash v (number κ.new y.1) (number κ.new i) y.2)) _).bind fun _ _ => (quiet_ask s _).bind fun _ _ => trivial
theorem aside_fell (i : Party G) : Aside (Vault.fell s.vault Rung.rd i) fun k => k.fallen = s.vault.fallen ++ [i] :=
  (quiet_mapM (fun _ => by exact fun _ _ => trivial) _).bind fun _ _ => rfl
/-- A call of the further points is one call of the PRF at the KEM, or no call of it. -/
theorem more_cases (x : More G) : (∃ k y, ∃ e : x = .half k y, s.more x = e ▸ Rung.ringed (.ask k y)) ∨ Quiet (s.more x) := by
  cases x with
  | half k y => exact .inl ⟨k, y, rfl, rfl⟩
  | source | wide | context => exact .inr (quiet_rx _)
  | pad => exact .inr (quiet_pad ..)
  | coins y t i j =>
    refine .inr ?_
    simp only [Rung.more]; cases List.find? _ s.vault.draws
    · exact quiet_rx _
    · simp only [Option.elim_some]; split_ifs
      · cases List.lookup _ s.coins; exacts [quiet_rx _, trivial]
      · exact quiet_rx _
/-- The streams of a key run, once the key is formed. -/
theorem aside_streams (i j : Party G) (h rid) (R x) : Aside (do
    let y ← s.under i j h R (.run rid (pairOf i j))
    pure (update (← s.ask (.streams y (nums h R x.1 x.2))) .online (← s.padded i j h R rid x), s)) fun r => r.2 = s :=
  (quiet_under ..).bind fun _ _ => (quiet_ask ..).bind fun _ _ => Aside.bind (P := fun _ => True) (by cases h; exacts [quiet_rx _, quiet_pad ..]) fun _ _ => rfl

/-! ## Fairness -/
theorem tails_encode (x y z : Bytes) (c d : Ct) : tails (encode [x, y, z, List.ofFn c, List.ofFn d]) = [List.ofFn d, List.ofFn c] := by
  have e (u : Ct) : ∃ l : Bytes, l.length = 3 ∧ encode [List.ofFn u] = l ++ List.ofFn u :=
    ⟨.ofNat 256 2 :: (le 2 (8 * 1568)).reverse, by simp [le], by rw [encode_form, List.flatMap_singleton, List.length_ofFn, ← show (8 * 1568).log2 / 8 + 1 = 2 by decide]⟩
  obtain ⟨l, n, u⟩ := e c; obtain ⟨l', n', u'⟩ := e d
  have : encode [x, y, z, List.ofFn c, List.ofFn d] = (encode [x, y, z] ++ l ++ List.ofFn c) ++ (l' ++ List.ofFn d) := by
    rw [List.append_assoc _ l, ← u, ← u']; simp only [encode_form, ← List.flatMap_append]; rfl
  have take (a : Bytes) (u : Ct) : (a ++ List.ofFn u).rtake 1568 = List.ofFn u := by
    rw [List.rtake, List.length_append, List.length_ofFn, Nat.add_sub_cancel, List.drop_left]
  rw [tails, this, List.rdrop, List.length_append, show (l' ++ List.ofFn d).length = 1571 by rw [List.length_append, n', List.length_ofFn], Nat.add_sub_cancel,
    List.take_left, take, ← List.append_assoc, take]
/-- Both ciphertexts of a name end the inputs of its halves. -/
theorem tail_input (a b c d : Party G) (h : Handle G) : List.ofFn (h.from a b) ∈ tails (h.input c d) := by
  unfold Handle.input Handle.from; dsimp only
  split_ifs <;> simp only [tails_encode, Prod.fst_swap, Prod.snd_swap, List.mem_cons, true_or, or_true]
theorem ofFn_asCt {b : Bytes} (h : b.length = 1568) : List.ofFn (asCt b) = b :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun n _ u => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ u
/-- Each number that a sender keeps is that of its ciphertext at the KEM. -/
def Tied (m : List (Bytes × ℕ)) (l : List ((Party G × Party G × Ct) × (ℕ ⊕ Bytes))) : Prop := ∀ x ∈ l, ∀ n, x.2 = .inl n → (List.ofFn x.1.2.2, n) ∈ m
theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a', b'⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · cases h; obtain rfl : a = a' := eq_of_beq ‹_›; exact .head _
    · exact .tail _ (ih h)
variable {s}
theorem form_fair {m : List (Bytes × ℕ)} (j : Tied m s.kept) (i x) : Obeys (onRing.side _) m (Rung.form i s x) fun s' m' => Tied m' s'.kept := by
  obtain ⟨a, _ | h⟩ := x
  · exact j
  simp only [Rung.form, Option.elim_some]; split_ifs
  · exact j
  cases e : s.kept.lookup (i, a, h.from i a) with
  | none => exact ⟨trivial, fun _ _ => ⟨tail_input .., fun _ _ => j⟩⟩
  | some y =>
    rcases y with n | k
    · exact ⟨⟨_, j _ (mem_of_lookup e) n rfl, tail_input ..⟩, fun _ _ => ⟨tail_input .., fun _ _ => j⟩⟩
    · exact ⟨trivial, fun _ _ => ⟨tail_input .., fun _ _ => j⟩⟩
theorem forms_fair (i) (l : List (Party G × Option (Handle G))) : ∀ {s : Rung G} {m : List (Bytes × ℕ)}, Tied m s.kept →
    Obeys (onRing.side _) m (l.foldlM (Rung.form i) s) fun s' m' => Tied m' s'.kept := by
  induction l with
  | nil => exact id
  | cons x l ih => intro s m j; rw [List.foldlM_cons]; exact (form_fair j i x).bind fun _ _ => ih
theorem fair_step (x : Svc G) (s : Rung G) (m : List (Bytes × ℕ)) (j : Tied m s.kept) : Obeys (onRing.side _) m (Rung.answer W x s) fun r m' => True ∧ Tied m' r.2.kept := by
  have still {β : Type} {p : Rings G β} (h : Quiet p) : Obeys (onRing.side _) m ((·, s) <$> p) fun r m' => True ∧ Tied m' r.2.kept :=
    (h.map (S := fun r => r.2 = s) fun _ _ => rfl).obeys fun _ e => ⟨trivial, e ▸ j⟩
  cases x with
  | ora | side => exact still fun _ => trivial
  | ask x => exact still (quiet_ask s x)
  | pk => exact ⟨trivial, j⟩
  | more x =>
    rcases more_cases s x with ⟨k, y, rfl, -⟩ | q
    exacts [⟨trivial, fun _ _ => ⟨trivial, j⟩⟩, still q]
  | fall i =>
    rw [Rung.answer]; split_ifs
    · exact ⟨trivial, j⟩
    · exact ⟨trivial, fun _ _ => Aside.obeys (P := fun r : Store G × Rung G => r.2.kept = s.kept) ((aside_fell s i).bind fun _ _ => rfl) fun _ e => ⟨trivial, e ▸ j⟩⟩
  | wish i x =>
    rw [Rung.answer]; split_ifs
    · exact ⟨trivial, j⟩
    cases x with
    | old κ x =>
      refine (forms_fair i _ j).bind fun s' m' j' => ((quiet_answering s' i κ x).bind (S := fun r => r.2.kept = s'.kept) fun _ _ => ?_).obeys fun _ e => ⟨trivial, e ▸ j'⟩
      cases x <;> rfl
    | cts => exact still (quiet_rd _)
    | context => exact still (quiet_rx _)
    | wide => exact ((quiet_rd _).bind (S := fun r => r.2 = s) fun _ _ => (quiet_rx _).bind fun _ _ => (quiet_rx _).map fun _ _ => rfl).obeys fun _ e => ⟨trivial, e ▸ j⟩
    | flow a h rid out R => exact (form_fair j i _).bind fun s' m' j' => (aside_streams s' i a h rid R _).obeys fun _ e => ⟨trivial, e ▸ j'⟩
    | send u t a =>
      rw [Rung.wish]
      cases s.sends.lookup (i, u, t, a) with
      | some c => exact ⟨trivial, j⟩
      | none =>
        rw [Option.elim_none]; split_ifs
        · exact ⟨trivial, fun _ _ => ⟨trivial, fun y v n e => (List.mem_append.1 v).elim (j y · n e) fun v => by cases List.mem_singleton.1 v; cases e⟩⟩
        refine ⟨rfl, fun r f => ⟨trivial, ?_⟩⟩
        rcases r with _ | c
        · exact j
        intro y v n e
        refine (List.mem_append.1 v).elim (fun v => .tail _ (j y v n e)) fun v => ?_
        cases List.mem_singleton.1 v; cases e
        rw [ofFn_asCt (f c rfl)]; exact .head _

/-! ## Counts -/
def flows : Svc G → Bool := (· matches .wish _ (.flow ..))
abbrev Names (G : Setup) := List (Party G × Party G × Handle G)
def Uses (n : Names G) : Svc G → Prop | .wish i (.old κ x) => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ n | _ => True
def added : Svc G → Names G | .wish i (.flow j h ..) => h.toList.map (i, j, ·) | _ => []
/-- The calls of the adversary and the flows that are left, and the names in use. -/
def counting : Mon (ℕ × ℕ × Names G) (Svc.Ans (G := G)) :=
  ⟨fun m x => x.marked.toNat ≤ m.1 ∧ (flows x).toNat ≤ m.2.1 ∧ Uses m.2.2 x, fun _ _ => True,
    fun m x _ => (m.1 - x.marked.toNat, m.2.1 - (flows x).toNat, added x ++ m.2.2)⟩
theorem counted_of {p : Served G α} : ∀ {q f l n}, Law.Calls Svc.marked p q → Law.Calls flows p f → Owned p l n → Obeys counting (q, f, n) p fun _ _ => True := by
  induction p with
  | ret a => intros; trivial
  | draw d k ih => exact fun a b c y u => ih y (a y u) (b y u) (c y u)
  | ask x k ih =>
    intro q f l n a b c
    have : Uses n x ∧ ∀ r, ∃ l, Owned (k r) l (added x ++ n) := by
      rcases x with _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | _ | _ | _⟩
      case wish.old => exact ⟨c.1, fun r => ⟨_, c.2 r⟩⟩
      case wish.send | wish.flow => exact ⟨trivial, fun r => ⟨_, c.2 r⟩⟩
      all_goals exact ⟨trivial, fun r => ⟨_, c r⟩⟩
    exact ⟨⟨a.1, b.1, this.1⟩, fun r _ => (this.2 r).elim fun _ => ih r (a.2 r) (b.2 r)⟩
/-- The key behind each name of a standing party is formed. -/
def Formed (n : Names G) (s : Rung G) : Prop := ∀ y ∈ n, y.1 ∈ s.vault.fallen ∨ (s.keys.lookup y).isSome
theorem forms_none (i) (l : List (Party G × Option (Handle G))) (h : ∀ x ∈ l, ∀ y ∈ x.2, (s.keys.lookup (i, x.1, y)).isSome) :
    l.foldlM (Rung.form i) s = pure s := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : Rung.form i s x = pure s := by
      obtain ⟨a, _ | y⟩ := x
      exacts [rfl, if_pos (h _ (.head _) y rfl)]
    rw [List.foldlM_cons, this, pure_bind, ih fun x u => h x (.tail _ u)]
theorem form_count {n : Names G} {c : ℕ} (f : Formed n s) (l : 2 ≤ c) (i a h) :
    Obeys (countRing.side _) c (Rung.form i s (a, h)) fun s' c' => c - 2 ≤ c' ∧ Formed (h.toList.map (i, a, ·) ++ n) s' := by
  rcases h with _ | h
  · exact ⟨Nat.sub_le .., f⟩
  simp only [Rung.form, Option.elim_some]; split_ifs with u
  · exact ⟨Nat.sub_le .., List.forall_mem_cons.2 ⟨.inr u, f⟩⟩
  have new (k) : Formed ((i, a, h) :: n) { s with keys := s.keys ++ [((i, a, h), k)] } :=
    List.forall_mem_cons.2 ⟨.inr (by simp [List.lookup_append]), fun y v => (f y v).imp_right fun w => by simp [List.lookup_append, w]⟩
  rcases (s.kept.lookup (i, a, h.from i a)).getD (.inr (List.ofFn (0 : Short))) with _ | _
  all_goals exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨show 1 ≤ c - 1 by omega, fun _ _ => ⟨show c - 2 ≤ c - 1 - 1 by omega, new _⟩⟩⟩
theorem count_step (x : Svc G) (s : Rung G) (m : ℕ × ℕ × Names G) (c : ℕ) (j : m.1 + 2 * m.2.1 ≤ c ∧ Formed m.2.2 s) (o : counting.ok m x) :
    Obeys (countRing.side _) c (Rung.answer W x s) fun r c' => True ∧
      (m.1 - x.marked.toNat) + 2 * (m.2.1 - (flows x).toNat) ≤ c' ∧ Formed (added x ++ m.2.2) r.2 := by
  obtain ⟨l, f⟩ := j
  obtain ⟨o₁, o₂, o₃⟩ := o
  have same : (m.1 - x.marked.toNat) + 2 * (m.2.1 - (flows x).toNat) ≤ c := by omega
  have calm {p : Rings G (x.Ans × Rung G)} (e : added x = []) (h : Aside p fun r => r.2.keys = s.keys ∧ s.vault.fallen ⊆ r.2.vault.fallen) :
      Obeys (countRing.side _) c p fun r c' => True ∧ (m.1 - x.marked.toNat) + 2 * (m.2.1 - (flows x).toNat) ≤ c' ∧ Formed (added x ++ m.2.2) r.2 :=
    h.obeys fun r u => ⟨trivial, same, by rw [e]; exact fun y v => (f y v).imp (u.2 ·) (u.1 ▸ ·)⟩
  have one : s.keys = s.keys ∧ s.vault.fallen ⊆ s.vault.fallen := ⟨rfl, fun _ => id⟩
  cases x with
  | ora | side => exact calm rfl fun _ => one
  | ask x => exact calm rfl ((quiet_ask s x).map fun _ _ => one)
  | pk => exact calm rfl one
  | more x =>
    rcases more_cases s x with ⟨k, y, rfl, -⟩ | q
    · change 1 ≤ m.1 at o₁
      exact ⟨show 1 ≤ c by omega, fun _ _ => ⟨trivial, show m.1 - 1 + 2 * (m.2.1 - 0) ≤ c - 1 by omega, f⟩⟩
    · exact calm rfl (q.map fun _ _ => one)
  | fall i =>
    rw [Rung.answer]; split_ifs
    · exact calm rfl one
    · exact ⟨Nat.zero_le _, fun _ _ => calm rfl ((aside_fell s i).bind fun _ e => ⟨rfl, e ▸ List.subset_append_left ..⟩)⟩
  | wish i x =>
    rw [Rung.answer]; split_ifs with u
    · refine ⟨trivial, same, fun y v => (List.mem_append.1 v).elim (fun v => .inl ?_) (f y)⟩
      cases x with
      | flow a h => obtain ⟨_, -, rfl⟩ := List.mem_map.1 v; exact u.resolve_right id
      | _ => cases v
    cases x with
    | old κ x =>
      rw [Rung.wish, forms_none i _ fun y v h e => ?_, pure_bind]
      · exact calm rfl ((quiet_answering s i κ x).bind fun _ _ => by cases x <;> exact one)
      obtain ⟨a, v', rfl⟩ := List.mem_map.1 v
      exact (f _ (o₃ a v' h e)).resolve_left fun w => u (.inl w)
    | cts => exact calm rfl ((quiet_rd _).map fun _ _ => one)
    | context => exact calm rfl ((quiet_rx _).map fun _ _ => one)
    | wide => exact calm rfl ((quiet_rd _).bind fun _ _ => (quiet_rx _).bind fun _ _ => (quiet_rx _).map fun _ _ => one)
    | flow a h rid out R =>
      change 1 ≤ m.2.1 at o₂
      exact (form_count f (by omega) i a h).bind fun s' c' j' => (aside_streams s' i a h rid R _).obeys fun _ e =>
        ⟨trivial, show m.1 - 0 + 2 * (m.2.1 - 1) ≤ c' by omega, e ▸ j'.2⟩
    | send v t a =>
      rw [Rung.wish]
      cases s.sends.lookup (i, v, t, a) with
      | some c => exact calm rfl one
      | none =>
        rw [Option.elim_none]; split_ifs
        · exact calm rfl fun _ => one
        · exact ⟨Nat.zero_le _, fun r _ => ⟨trivial, same, by cases r <;> exact f⟩⟩
end Fairness
open MoulinMajority.Linking.Fairly (obeys_run idle obeys_idle) in
open MoulinMajority.Adaptive.OnBytes.Linking.Over (fair_of calls_of) in
theorem ringIsFair : RingIsFair := fun G W B M t own _ =>
  ⟨fun pk => fair_of (obeys_run (w := idle _) (m := ()) (ringing W) (fun _ m s => Fairness.Tied m s.kept) (fun _ _ _ => nofun)
      (fun x s _ m j _ => Fairness.fair_step x s m j) (fun _ _ _ => trivial) (fun _ => obeys_idle _) (i := pk)),
    fun n h pk => calls_of (obeys_run (w := Fairness.counting) (m := (n, 2 * G.n * M, [])) (ringing W) (fun m c s => m.1 + 2 * m.2.1 ≤ c ∧ Fairness.Formed m.2.2 s)
      (fun _ _ => ⟨show n + 2 * (2 * G.n * M) ≤ n + 4 * G.n * M from le_of_eq (by ring), nofun⟩)
      (fun x s m c j o => Fairness.count_step x s m c j o) (fun _ _ _ => trivial) (fun _ => Fairness.counted_of h t.flows own) (i := pk))⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
