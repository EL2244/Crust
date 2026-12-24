import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.JoinMsgSecrets
import Refine.MoulinMajorityFull.Proof.JoinTakeMidJoin
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.BytePack
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} {X : Tables}

def Gives (X : Tables) (p : Prg α) (P : α → Prop) : Prop := ∃ a, P a ∧ ∀ L, EndsP X p L (.ok a) L
theorem Gives.pure {a : α} {P : α → Prop} (h : P a) : Gives X (Pure.pure a) P := ⟨a, h, endsP_pure a⟩
theorem Gives.fn (f : Fun) : Gives X (query (.fn f)) fun _ => True := ⟨_, trivial, fun L => endsP_query (ends_fn f L)⟩
theorem Gives.bind {p : Prg α} {P Q} {f : α → Prg β} (h : Gives X p P) (g : ∀ a, P a → Gives X (f a) Q) : Gives X (p >>= f) Q :=
  let ⟨a, u, e⟩ := h; let ⟨b, v, e'⟩ := g a u; ⟨b, v, fun L => endsP_bind_ok (e L) (e' L)⟩
theorem Gives.map {p : Prg α} {P Q} {f : α → β} (h : Gives X p P) (g : ∀ a, P a → Q (f a)) : Gives X (f <$> p) Q :=
  let ⟨a, u, e⟩ := h; ⟨f a, g a u, fun L => endsP_map (e L) f⟩
theorem Gives.seq {p : Prg (α → β)} {q : Prg α} {P Q} (h : Gives X p P) (g : Gives X q Q) : Gives X (p <*> q) fun _ => True :=
  let ⟨_, _, e⟩ := h; let ⟨_, _, e'⟩ := g; ⟨_, trivial, fun L => endsP_seq (e L) (e' L)⟩
theorem Gives.mapM {f : α → Prg β} {P : α → β → Prop} (l : List α) (h : ∀ a ∈ l, Gives X (f a) (P a)) :
    Gives X (l.mapM f) (List.Forall₂ P l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ u => (ih fun b m => h b (by simp [m])).bind fun _ v => .pure (.cons u v)
theorem Gives.each (n : ℕ) {f : Fin n → Prg β} (h : ∀ i, Gives X (f i) fun _ => True) : Gives X (Common.each n f) fun _ => True := by
  choose g _ e using h
  exact ⟨g, trivial, fun L => endsP_each n f g L fun i L => e i L⟩
theorem Gives.mono {p : Prg α} {P Q : α → Prop} (h : Gives X p P) (g : ∀ a, P a → Q a) : Gives X p Q :=
  let ⟨a, u, e⟩ := h; ⟨a, g a u, e⟩

theorem read_length (s : MoulinMajority.Stream) (a n : ℕ) : (s.read a n).length = n := by simp [Stream.read]
theorem size_ne (z : Form) : z.size ≠ 1 := by
  induction z with
  | nil => decide
  | cons x l ih =>
    have e : Form.size (x :: l) = (x.2 * width x.1 + 7) / 8 + Form.size l := by simp [Form.size]
    rw [e]; unfold width; split <;> omega
theorem flatten_ne {l : List Bytes} (h : ∀ y ∈ l, y.length ≠ 1) : l.flatten.length ≠ 1 := by
  induction l with
  | nil => decide
  | cons y l ih =>
    have := h y (by simp); have := ih fun z m => h z (by simp [m])
    rw [List.flatten_cons, List.length_append]; omega
theorem flatten_const {l : List α} {v : List Bytes} {n : ℕ} (h : List.Forall₂ (fun _ y => y.length = n) l v) :
    v.flatten.length = n * l.length := by
  induction h with
  | nil => rfl
  | cons u _ ih => rw [List.flatten_cons, List.length_append, u, ih, List.length_cons]; ring
theorem forall₂_right {l : List α} {v : List β} {P : β → Prop} (h : List.Forall₂ (fun _ y => P y) l v) : ∀ y ∈ v, P y := by
  induction h with
  | nil => nofun
  | cons u _ ih => intro y m; rcases List.mem_cons.1 m with rfl | m; exacts [u, ih y m]

variable (H : Here G)
theorem entry_gives (b : Message G) (f : MoulinMajority.Field G) : Gives X (H.entry b f) fun y =>
    (f ≠ .nonces → (∀ s s', f ≠ .ciphertexts s s') → ((∃ s, f = .octets s) → ∀ y ∈ H.seeds, y.length = 64) → y.length ≠ 1) ∧
    match f with
    | .echo .. => y.length = (f.entry H.l.task H.l.party).size | .batched _ z => y.length = Form.size [z]
    | .sum _ z => y.length = z.size | _ => True := by
  have reads {ι : Type} (l : List ι) (g : ι → Prg MoulinMajority.Stream) (hg : ∀ i, Gives X (g i) fun _ => True) :
      Gives X (List.flatten <$> l.mapM fun i => (·.read 0 192) <$> g i) fun y => y.length ≠ 1 :=
    (Gives.mapM (P := fun _ y => y.length ≠ 1) l fun i _ => (hg i).map fun _ _ => by rw [read_length]; decide).map
      fun _ u => flatten_ne (forall₂_right u)
  cases f with
  | nonces => exact .pure ⟨fun h => absurd rfl h, trivial⟩
  | ciphertexts s s' => exact .pure ⟨fun _ h => absurd rfl (h s s'), trivial⟩
  | deal d =>
    refine .pure ⟨fun _ _ _ => flatten_ne fun y m => ?_, trivial⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    rw [Byte.pack_length]; exact size_ne _
  | octets s =>
    unfold Here.entry
    rcases H.l.n with _ | _ | n
    · exact (reads H.seeds.zipIdx _ fun _ => .fn _).mono fun _ u => ⟨fun _ _ _ => u, trivial⟩
    · exact (reads _ _ fun _ => .fn _).mono fun _ u => ⟨fun _ _ _ => u, trivial⟩
    · refine .pure ⟨fun _ _ h => flatten_ne fun y m => ?_, trivial⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      rw [List.getD_eq_getElem?_getD]
      cases e : H.seeds[j]? with
      | none => decide
      | some z => rw [Option.getD_some, h ⟨_, rfl⟩ z (List.mem_of_getElem? e)]; decide
  | packed n =>
    refine .pure ⟨fun _ _ _ => flatten_ne fun y m => ?_, trivial⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    rw [Byte.pack_length]; exact size_ne _
  | _ => exact .pure ⟨fun _ _ _ => by rw [Byte.pack_length]; exact size_ne _, by first | trivial | exact Byte.pack_length ..⟩
theorem fields_late (hn : H.l.attempts = 0 → H.l.n ≠ 0) : ∀ f ∈ H.l.fields,
    f ≠ .nonces ∧ (∀ s s', f ≠ .ciphertexts s s') ∧ ((∃ s, f = .octets s) → H.l.attempts = 0) := by
  intro f hf
  unfold Link.fields at hf
  split at hf
  · next z =>
    obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (hn z)
    rw [e, show H.l.task.rounds.getD (m + 1) [] = H.l.task.rounds.tail.getD m [] by cases H.l.task.rounds <;> simp] at hf
    obtain ⟨row, u, v⟩ := Msg.mem_getD_row hf
    refine ⟨?_, fun s s' => ?_, fun _ => z⟩ <;> rintro rfl <;> revert row <;> rcases H.l.task with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp [Task.rounds, checkRounds]
  · obtain ⟨row, u, v⟩ := Msg.mem_getD_row hf
    refine ⟨?_, fun s s' => ?_, ?_⟩
    · rintro rfl; revert row; simp [onlineRounds]
    · rintro rfl; revert row; simp [onlineRounds]
    · rintro ⟨s, rfl⟩; exfalso; revert row; simp [onlineRounds]
theorem message_gives (b : Message G) (bare : H.bare = false) (hn : H.l.attempts = 0 → H.l.n ≠ 0 ∧ ∀ y ∈ H.seeds, y.length = 64) :
    Gives X (H.message b) fun m => m.length ≠ 1 ∧ ∀ f, H.l.fields = [f] → H.l.party ∈ f.senders H.l.task →
      match f with
      | .echo .. => m.length = (f.entry H.l.task H.l.party).size + 32 * (f.targets H.l.task H.l.party).length
      | .batched _ z => m.length = Form.size [z] + 32 * (f.targets H.l.task H.l.party).length
      | .sum _ z => m.length = z.size
      | _ => True := by
  unfold Here.message
  refine (Gives.mapM (P := fun f y => y.length ≠ 1 ∧ match f with
      | .echo .. => y.length = (f.entry H.l.task H.l.party).size + 32 * (f.targets H.l.task H.l.party).length
      | .batched _ z => y.length = Form.size [z] + 32 * (f.targets H.l.task H.l.party).length
      | .sum _ z => y.length = z.size
      | _ => True) _ fun f hf => (entry_gives H b f).bind fun x ⟨u, v⟩ => ?_).map fun l hl => ⟨?_, fun f e s => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := fields_late H (fun z => (hn z).1) f (List.mem_filter.1 hf).1
    replace u := u a1 a2 fun o => (hn (a3 o)).2
    have tags (w : String) (y : Party G → Bytes) : Gives X ((x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j =>
        H.tag j w H.l.party j (y j)) fun m => m.length = x.length + 32 * (f.targets H.l.task H.l.party).length :=
      (Gives.mapM (P := fun _ y => y.length = 32) _ fun j _ => (Gives.fn _).map fun _ _ => read_length ..).map fun _ h => by
        rw [List.length_append, flatten_const h]
    cases f with
    | echo => simp only [bare]; exact (tags _ _).mono fun m e => ⟨by omega, by rw [e, v]⟩
    | batched => simp only [bare]; exact (tags _ _).mono fun m e => ⟨by omega, by rw [e, v]⟩
    | _ => exact .pure ⟨u, v⟩
  · refine flatten_ne fun y m => ?_
    generalize List.filter _ _ = a at hl
    induction hl with
    | nil => cases m
    | cons u _ ih => rcases List.mem_cons.1 m with rfl | m; exacts [u.1, ih m]
  · rw [e, List.filter_cons_of_pos (by simpa using s), List.filter_nil] at hl
    cases hl with | cons u v => cases v; rw [List.flatten_singleton]; exact u.2
theorem arc_gives (o i j : Party G) : Gives X (H.arc o i j) fun _ => True := by
  unfold Here.arc
  refine (Gives.mapM (P := fun _ _ => True) _ fun u _ => Gives.seq (P := fun _ => True) (Q := fun _ => True)
    (Gives.map (P := fun _ => True) ?_ fun _ _ => trivial) ?_).bind fun _ _ => .pure trivial
  all_goals
    dsimp only
    split
    · exact (Gives.fn _).map fun _ _ => trivial
    · split
      · split
        · exact (Gives.fn _).map fun _ _ => trivial
        · exact .pure trivial
      · exact .pure trivial
theorem mid_gives {n : ℕ} (hn : n ≠ 22) (x : Cut G) (r : Broadcast G) (κ : Here G → Run G β) (H₀ : Here G) (L : Line) :
    ∃ named d, next X (Run.prog (takeMid n x r H κ) H₀) L =
      next X (Run.prog (κ (midHere n x r H named d H.wide)) (midHere n x r H named d H.wide)) L := by
  obtain ⟨named, -, e1⟩ : Gives X (if n = 0 then ((H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party).mapM fun j =>
      (fun x y => (j, x, y)) <$> H.arc j H.l.party j <*> H.arc j j H.l.party else pure []) fun _ => True := by
    split
    · exact (Gives.mapM (P := fun _ _ => True) _ fun j _ => Gives.seq (P := fun _ => True)
        ((arc_gives H ..).map fun _ _ => trivial) (arc_gives H ..)).mono fun _ _ => trivial
    · exact .pure trivial
  obtain ⟨d, -, e2⟩ : Gives X (if n = 1 then H.seeds.zipIdx.mapM fun ((y, c) : Bytes × ℕ) =>
      (fun v => ditherOf H.l.task.roundingRow (Moulin.Engine.nth v)) <$> each 8 fun j => gAt "dither" (y :: H.l.dither c ++ [le 2 j]) else pure [])
      fun _ => True := by
    split
    · exact (Gives.mapM (P := fun _ _ => True) _ fun ⟨_, _⟩ _ => (Gives.each 8 fun _ => by exact .fn _).map fun _ _ => trivial).mono
        fun _ _ => trivial
    · exact .pure trivial
  refine ⟨named, d, ?_⟩
  unfold takeMid
  rw [next_run_bind_ok X (endsR_lift (e1 L)), next_run_bind_ok X (endsR_lift (e2 L))]
  simp only [hn, false_and, ↓reduceIte]
  rw [next_run_bind_ok X (endsR_lift (endsP_pure _ L)), next_run_bind_ok X (endsR_set _ _ _)]
  rfl
end Refine.MoulinMajorityFull.Send
