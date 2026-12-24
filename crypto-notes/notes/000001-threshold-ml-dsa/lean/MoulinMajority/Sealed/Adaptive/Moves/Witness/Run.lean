import MoulinMajority.Sealed.Adaptive.Moves.Witness.Turns
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Course
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Met
/-! # A key is made and moved across falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {S : Party G × Party G → Dig} {h x : Party G → Dig} {F : Party G → Option ℕ} {z : Both T K G}

/-! ## The turns of one run -/
section
variable {t : Task G} {y : List Bytes} {p n n₀ : ℕ} {rid : Dig} {g : (z : Ora) → z.Ans} {A : Table G} {v u : Party G → Vals} {key : KeyInfo} {b : ℕ → Party G → Message G}
  {P : ℕ → Party G → Memory G → Prop} {mac : Party G → Party G → Dig → Tagged → Mac} {mark : Party G → Party G → Dig → Mark} {M : Task G → Dig → Prop} {name : Bytes}
  {st : Party G → Store G} {κ : Party G → Ring G} {N : Party G → List (Bytes × Record G)}
theorem Stage.turn (C : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hedge : ∀ i, (st i).1.2 = h i) (hM : M t rid) {name' r} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r)
    (hn : n ≤ lastOf t + 1) : ∃ r' z' name'', runs o (turn T K p t y n r) z = (r', z') ∧ Calmly z z' ∧ Stage o h x t y p rid v u key b P mac mark M name st κ N name'' (n + 1) z' r' ∧
      (n = lastOf t + 1 → name'' = name') := by
  rcases n with _ | _ | n
  · obtain ⟨r', z', a, c, e⟩ := s.start C hedge; exact ⟨r', z', _, a, c, e, fun _ => rfl⟩
  · obtain ⟨r', z', a, c, e⟩ := s.greet C hM; exact ⟨r', z', _, a, c, e, fun _ => rfl⟩
  · obtain ⟨r', z', _, a, c, e, f⟩ := s.later C hM (by omega) (by omega); exact ⟨r', z', _, a, c, e, fun w => f (by omega)⟩
variable (K o h x t y p st N) in
/-- What the fall of machine i before turn n shows. -/
def Shown (n : ℕ) (i : Party G) (s : Machine G) : Prop := s.1 = (if 1 ≤ n ∧ i ∈ everyone t then started K o i h x t y (st i) else st i) ∧
  (s.2.named = N i ↔ ¬ (lastOf t < n ∧ i ∈ tagging t (lastOf t))) ∧ (1 ≤ n → i ∈ tagging t n → Inside p t n s)
theorem Stage.shown (C : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) {name' r} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r)
    (hn : n ≤ lastOf t + 1) (i) : Shown K o h x t y p st N n i (z.held i) := by
  refine ⟨(s.store i).1, by rw [s.named]; split_ifs with c <;> simp [c], fun pos m => ?_⟩
  obtain rfl | two := pos.eq_or_lt
  · exact ⟨_, (s.one rfl).2 i ((tagging_sub C.kind).2.1 m), rfl, rfl, rfl, .inl rfl⟩
  · obtain ⟨τ, now⟩ := s.now two hn
    obtain ⟨⟨a, e, si⟩, -⟩ := now i (tag_le C.kind (Nat.sub_le ..) m)
    exact ⟨a, e, si.task, si.live (by rwa [Nat.sub_add_cancel pos]), by rw [si.depth C.course]; omega, .inr ((C.course.shows _ _ _ si.mem).2.1 _ rfl)⟩
variable (K o h x t y p st N F n₀) in
/-- From z₀ to z the machines of the schedule fell before the turns below n. -/
def Since (z₀ : Both T K G) (n : ℕ) (z : Both T K G) : Prop := z.w.shared = z₀.w.shared ∧ z₀.w.log.events <:+ z.w.log.events ∧ ∀ i, (z.w.log.Corrupt i ↔ ∃ k ∈ F i, k < n₀ + n) ∧
  (z₀.w.log.Corrupt i → z.w.state i = z₀.w.state i) ∧ ∀ k < n, F i = some (n₀ + k) → Shown K o h x t y p st N k i (z.w.state i)
theorem Stage.next (C : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hedge : ∀ i, (st i).1.2 = h i) (hM : M t rid) {name' r z₀} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r)
    (f : Since K o h x F t y p n₀ st N z₀ n z) (hn : n ≤ lastOf t + 1) : ∃ z₁ r' z' name'', runs o (falls T K F (n₀ + n)) z = ((), z₁) ∧ runs o (Witness.turn T K p t y n r) z₁ = (r', z') ∧
      Stage o h x t y p rid v u key b P mac mark M name st κ N name'' (n + 1) z' r' ∧ Since K o h x F t y p n₀ st N z₀ (n + 1) z' ∧ (n = lastOf t + 1 → name'' = name') := by
  obtain ⟨sh, sub, f⟩ := f
  have up (i) (e : F i = some (n₀ + n)) : ¬ z.w.log.Corrupt i := fun v => by obtain ⟨k, a, b⟩ := (f i).1.1 v; cases e.symm.trans a; omega
  obtain ⟨z₁, r₁, w⟩ := runs_falls (o := o) (F · = some (n₀ + n)) id injective_id z s.tidy.taken up (const _ ()) ()
  obtain ⟨r', z₂, name'', r₂, cm, s', en⟩ := (s.fell w (runs_grows r₁)).turn C hedge hM hn
  refine ⟨z₁, r', z₂, name'', (runs_map ..).trans (congrArg (fun y : (Party G → Unit) × Both T K G => ((), y.2)) r₁), r₂, s',
    ⟨cm.1.trans (w.shared.trans sh), sub.trans ((runs_grows r₁).trans cm.2.1), fun i => ⟨?_, fun c => ?_, fun k lt e => ?_⟩⟩, en⟩
  · rw [(cm.2.2 i).1, w.corrupt, (f i).1]
    exact ⟨fun v => v.elim (fun ⟨k, a, b⟩ => ⟨k, a, by omega⟩) fun v => ⟨_, v.1, by omega⟩,
      fun ⟨k, a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inl ⟨k, a, b⟩) fun b => .inr ⟨(show k = n₀ + n from b) ▸ a, i, rfl⟩⟩
  · rw [(cm.2.2 i).2 ((w.corrupt i).2 (.inl (sub.subset c))), w.state]; exact (f i).2.1 c
  · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
    · rw [(cm.2.2 i).2 ((w.corrupt i).2 (.inl ((f i).1.2 ⟨_, e, by omega⟩))), w.state]; exact (f i).2.2 k lt e
    · rw [(cm.2.2 i).2 ((w.corrupt i).2 (.inr ⟨e, i, rfl⟩)), w.state, s.tidy.taken.stands (up i e)]; exact s.shown C hn i
theorem turns_run (C : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hedge : ∀ i, (st i).1.2 = h i) (hM : M t rid) {z₀} (s₀ : Stage o h x t y p rid v u key b P mac mark M name st κ N [] 0 z₀ (0, fun _ => {}))
    (f₀ : ∀ i, z₀.w.log.Corrupt i ↔ ∃ k ∈ F i, k < n₀) : ∀ n ≤ lastOf t + 2, ∃ r z name', runs o (turns T K p t y F n₀ n) z₀ = (r, z) ∧
      Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r ∧ Since K o h x F t y p n₀ st N z₀ n z
  | 0, _ => ⟨_, _, _, rfl, s₀, rfl, List.suffix_refl _, fun i => ⟨f₀ i, fun _ => rfl, nofun⟩⟩
  | n + 1, hn => by
    obtain ⟨r, z, _, a, s, f⟩ := turns_run C hedge hM s₀ f₀ n (by omega)
    obtain ⟨z₁, r', z', name', a₁, a₂, s', f', -⟩ := s.next C hedge hM f (by omega)
    exact ⟨r', z', name', (runs_then o a).trans ((runs_then o a₁).trans a₂), s', f'⟩
end

/-! ## The end of a run -/
theorem runs_cohort (e : z.w.shared = keysOf K x) (ρ) : runs o (cohortOf T K ρ) z = (hashAt T K o x ρ, z) := by
  unfold cohortOf
  rw [runs_then o (runs_each o (v := keysOf K x) fun j => ?_), runs_map]; · erw [runs_look]; rw [hashAt, lead_hash]; rfl
  obtain ⟨d, w⟩ := z
  unfold runs
  rw [show Prog.serve (acting T K) (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes) d = .ask (.ideal none j) fun y => .ret (y.getD [], d) from rfl, ran_ask, Model.answer, if_pos (by simp)]
  exact congrArg (fun u : Party G → Bytes => (u j, (⟨d, w⟩ : Both T K G))) e
theorem stands_in (fit : G.Fit) {ρ} (ne : (G.members ρ).Nonempty) {S C : Finset (Party G)} (many : G.threshold ρ ≤ #S) (sub : S ⊆ G.members ρ) (few : #(G.members ρ ∩ C) ≤ G.f ρ + 1) : ∃ j ∈ S, j ∉ C := by
  have := ((fit.2 ρ).2.2.resolve_left ne.ne_empty).1
  by_contra! u
  have := (card_le_card fun j m => mem_inter.2 ⟨sub m, u j m⟩).trans few
  unfold Setup.f at this; omega
theorem full (fit : G.Fit) {ρ} (ne : (G.members ρ).Nonempty) : G.threshold ρ ≤ #(G.members ρ) := ((fit.2 ρ).2.2.resolve_left ne.ne_empty).2.1
theorem bears_of {w : Board T K G} {n} (b : G.Bears {i | (F i).isSome}) (f : ∀ i, w.log.Corrupt i ↔ ∃ k ∈ F i, k < n) : G.Bears (fallen w) := fun ρ =>
  (card_le_card (inter_subset_inter_left fun j m => by obtain ⟨k, a, -⟩ := (f j).1 (mem_fallen.1 m); simp [Option.mem_def.1 a])).trans (b ρ)
theorem Filed.stored {w : Board T K G} {name key} (f : Filed w name key) : Stored (asRead w).log key := let ⟨j, _, _, _, _, m, e, _⟩ := f; ⟨j, _, _, _, _, read_step.2 ⟨_, m, rfl⟩, e⟩
theorem Tidy.within (hG : Ready G) {M rid n k₀ r₀ key name} (t : Tidy M rid n z) (few : G.Bears (fallen z.w)) (hM : ∀ t r, M t r → t = born G ∧ r = 0 ∨ t = handed G k₀ ∧ r = r₀)
    (home : ∀ i, ∀ r ∈ (z.held i).2.named, r.2.1.committee ≤ 1) (once : ∀ i, ∀ a ∈ (z.w.state i).1.2.made, ∀ b ∈ (z.w.state i).1.2.made, a.1 = b.1 → a.2 = b.2) (f : Filed z.w name key) :
    Within key z.w := by
  obtain ⟨j, mj, sj⟩ := stands_in hG.1 hG.2.1 (full hG.1 hG.2.1) subset_rfl ((few 0).trans (Nat.le_succ _))
  have one (Q : Dig → Prop) (a) (v : ∀ y, Q y → y = a) {k} (pos : 0 < k) : {y | Q y}.ncard ≤ k := (Set.ncard_le_ncard (t := {a}) v).trans (by rw [Set.ncard_singleton]; exact pos)
  refine ⟨⟨read_fallen z.w ▸ few, fun _ r v => ⟨j, ?_, read_bad.not.2 (mem_fallen.not.1 sj), (t.line j r).1⟩⟩,
    ⟨⟨one _ 0 (fun _ ⟨_, v⟩ => (hM _ _ (t.marks _ _ v)).elim (·.2) (nomatch ·.1)) hG.2.2.2.1, one _ r₀ (fun _ ⟨_, _, _, v⟩ => (hM _ _ (t.marks _ _ v)).elim (nomatch ·.1) (·.2)) hG.2.2.2.2⟩,
      fed_read _, t.trusted⟩, fun ⟨i, a, ma, b, mb, e, ne⟩ => ne (once i a ma b mb e), f.stored, fun msg ⟨k, S, ts, ⟨i, _, _, _, _, a, e⟩, _, sub, many, did⟩ => ?_⟩
  · rcases hM _ _ (t.marks _ _ v) with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_union_left _ mj
  · obtain ⟨_, a, -⟩ := read_step.1 a
    obtain ⟨r, m, rfl⟩ := t.kept _ _ _ _ _ a k e
    have ne : (G.members r.2.1.committee).Nonempty := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (home i r m) with c | c <;> rw [c]
      exacts [hG.2.1, hG.2.2.1]
    obtain ⟨j, mj, sj⟩ := stands_in hG.1 ne many sub ((few _).trans (Nat.le_succ _))
    obtain ⟨_, _, _, _, _, v⟩ := did j mj (read_bad.not.2 (mem_fallen.not.1 sj))
    obtain ⟨c, v, e⟩ := read_step.1 v
    cases c <;> cases e
    exact t.mute _ _ _ _ _ v
theorem all_born : everyone (born G) = G.members 0 := union_empty _
theorem tag_born (d) : tagging (born G) d = G.members 0 := by simp only [tagging, taggers]; split_ifs <;> rfl

/-! ## The key generation -/
section
variable {g : (z : Ora) → z.Ans} {A : Table G} {key : KeyInfo} {c : ℕ → Vals} {s : Pair}
variable (T K o h x key c) in
/-- The records after the key generation. -/
def namedOne (name : Bytes) (i : Party G) : List (Bytes × Record G) := if i ∈ G.members 0 then [(name, key, curve (G.f 0) c (G.point i), ringKept 0 (ringOne T K o i h x))] else []
variable (o S h x F key c) in
/-- The state after the key generation. -/
structure Between (name : Bytes) (z : Both T K G) : Prop where
  tidy : Tidy (fun t r => t = born G ∧ r = 0) 0 28 z
  held : ∀ i, (z.held i).1 = storeOne T K o i S h x ∧ (z.held i).2.named = namedOne T K o h x key c name i ∧ ∀ q, 0 < q → (z.held i).2.procs q = none
  shared : z.w.shared = keysOf K x
  short : name.length = 64
  fell : ∀ i, (z.w.log.Corrupt i ↔ ∃ k ∈ F i, k < 29) ∧ (z.w.state i).1 ∈ [storeZero K i S h x, storeOne T K o i S h x]
theorem made_run (hG : Ready G) (ev : T.Even K) (home : key.committee = 0) (fin : Finds (g (.a key.rho)) key.t s) (zero : c 0 = keyAndGram (G.params 0).row s)
    (co : ∀ A', Alike A A' → ∃ b P, Course (born G) 0 g A' 0 key (fun j => curve (G.f 0) c (G.point j)) b P) (ch : Chosen T K o h x g A) (ap : Apart T K o x)
    (un : Unfailing K (born G) o h x (partsOne T K o x)) (bears : G.Bears {i | (F i).isSome}) :
    ∃ name, ∃ z : Both T K G, ran o (making T K F) (opening T K S h x) = (((key, name), z.d), z.w) ∧ Between o S h x F key c name z ∧ KeyMade o h x F s key name c z.w := by
  obtain ⟨A', mac, mark, al, hr⟩ := hears_born (S := S) hG ev ch un
  obtain ⟨b, P, co⟩ := co A' al
  have C : Scene T K o h x (born G) (partsOne T K o x) 0 g A' 0 (fun j => curve (G.f 0) c (G.point j)) key b P mac mark [] (fun i => storeZero K i S h x) (fun _ => ⟨fun _ => none, ∅⟩) fun _ => [] :=
    ⟨hG, ev, ap, .one, co, ch.1, fun i m => by have := hr i (all_born ▸ m); rwa [storeOne, if_pos (all_born ▸ m)] at this, (ch.2.1 _).symm, fun _ => rfl, fun _ => rfl, nofun,
      fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨r, z₁, name, a₁, s₁, f₁⟩ := turns_run (F := F) (n₀ := 0) (p := 0) (M := fun t r => t = born G ∧ r = 0) (z₀ := ⟨fun _ => none, opening T K S h x⟩) C (fun _ => rfl) ⟨rfl, rfl⟩
    ⟨tidy_opening, fun i => ⟨rfl, fun _ _ => rfl⟩, fun i => rfl, fun _ => ⟨fun _ => rfl, nofun⟩, nofun, nofun, nofun, nofun, nofun, nofun⟩ (fun _ => ⟨nofun, nofun⟩) 28 (show 28 ≤ 29 by decide)
  obtain ⟨z₂, r', z, _, a₂, a₃, st, ⟨sh, -, f⟩, e⟩ := s₁.next C (fun _ => rfl) ⟨rfl, rfl⟩ f₁ le_rfl
  obtain rfl := (e rfl).symm
  obtain ⟨nm, sd⟩ := s₁.stored rfl
  have held (i) : (z.held i).1 = storeOne T K o i S h x := (st.store i).1.trans (ite_congr (by simp [all_born]) (fun _ => rfl) fun _ => rfl)
  have named (i) : (z.held i).2.named = namedOne T K o h x key c name i := (st.named i).trans (by rw [home]; exact ite_congr (by simp [tag_born, lastOf]) (fun _ => rfl) fun _ => rfl)
  have few := bears_of bears fun i => (f i).1
  have states (i) : (z.w.state i).1 = if F i = some 0 then storeZero K i S h x else storeOne T K o i S h x := by
    by_cases u : z.w.log.Corrupt i
    · obtain ⟨k, a, lt⟩ := (f i).1.1 u
      rw [((f i).2.2 k (by omega) (by rw [zero_add]; exact a)).1, Option.mem_def.1 a, storeOne, all_born]
      rcases k with _ | k <;> simp
    · rw [st.tidy.taken.stands u, held, if_neg fun e : F i = some 0 => u ((f i).1.2 ⟨0, e, by omega⟩)]
  have among (i) : (z.w.state i).1 ∈ [storeZero K i S h x, storeOne T K o i S h x] := by rw [states]; split_ifs <;> simp
  obtain ⟨j, mj, sj⟩ := stands_in hG.1 hG.2.1 (full hG.1 hG.2.1) subset_rfl ((few 0).trans (Nat.le_succ _))
  have key' : ((List.finRange G.n).findSome? fun i => (r.2 i).stored).getD ⟨0, 0, 0, 0, 0⟩ = key := by
    cases e : (List.finRange G.n).findSome? fun i => (r.2 i).stored with
    | none => have := List.findSome?_eq_none_iff.1 e j (List.mem_finRange j); rw [sd, if_pos (tag_born _ ▸ mj)] at this; cases this
    | some k => obtain ⟨i, -, u⟩ := List.exists_of_findSome?_eq_some e; rw [sd] at u; split_ifs at u; cases u; rfl
  refine ⟨name, z, ?_, ⟨st.tidy, fun i => ⟨held i, named i, (st.store i).2⟩, sh, nm ▸ List.length_ofFn, fun i => ⟨(f i).1, among i⟩⟩,
    st.tidy.within hG (k₀ := key) (r₀ := 0) (name := name) few (fun _ _ => .inl) (fun i r m => ?_)
      (fun i => made_once (y := []) (key := key) hG home _ (List.mem_of_mem_dropLast (among i))) (st.tidy.stored j (mem_fallen.not.1 sj) _ (by rw [named, namedOne, if_pos mj]; exact List.mem_singleton_self _)),
    ⟨home, ch.1 _ ▸ fin, zero⟩, fun i m => ?_, fun i => ⟨(f i).1, fun n a m pos lt => ?_⟩⟩
  · have : runs o (do
        let y := bornParts G (← cohortOf T K 0); let x ← turns T K 0 (born G) y F 0 28
        falls T K F 28; let _ ← turn T K 0 (born G) y 28 x
        pure (((List.finRange G.n).findSome? fun i => (x.2 i).stored).getD ⟨0, 0, 0, 0, 0⟩, List.ofFn x.1) : Net T K G _) ⟨fun _ => none, opening T K S h x⟩ = ((key, name), z) := by
      rw [runs_then o (runs_cohort (x := x) rfl 0), runs_then o a₁, runs_then o a₂, runs_then o a₃, key', nm]; rfl
    exact congrArg (fun y : (KeyInfo × Bytes) × Both T K G => ((y.1, y.2.d), y.2.w)) this
  · rw [named, namedOne] at m; split_ifs at m
    exacts [by rw [List.mem_singleton.1 m]; exact home.trans_le zero_le_one, nomatch m]
  · obtain ⟨mi, si⟩ := mem_sdiff.1 m
    have up := mem_fallen.not.1 si
    obtain ⟨_, _, _, a, e₁, e₂⟩ := st.ended rfl i (tag_born _ ▸ mi) up
    refine ⟨⟨_, _, _, a, e₁, by rw [e₂, ridOf, ch.2.1]⟩, _, by rw [st.tidy.taken.stands up, named, namedOne, if_pos mi], fun j mj => ?_⟩
    rw [home] at mj
    exact ⟨(if_pos (mem_of_mem_erase mj)).trans (if_pos mj), by rw [st.tidy.taken.stands up, held]; exact (key_born hG un mi mj).1, fun l => by rw [states, if_neg l]; exact (key_born hG un mi mj).2⟩
  · obtain ⟨-, a₁, a₂⟩ := (f i).2.2 n lt (by rw [zero_add]; exact a)
    exact ⟨a₂ pos (tag_born _ ▸ m), a₁.trans (by simp [tag_born, m, lastOf]; omega)⟩

/-! ## The resharing -/
theorem nonce_at (ev : T.Even K) {t y} {s : Store G} (pk : s.2.pk = keysOf K x) (hedge : s.1.2 = h i) :
    nonceOf T K o i t y s = lead o 64 (prfIn (drawOf t o h y i) "sealed nonce" [keysOf K x i, le 8 0]) := by
  have br (a) : Brief [keysOf K x a] := brief_one (by rw [key_length ev]; norm_num)
  have kd := ((y.getD 1 []).headD 0).2
  have b : (if i ∈ t.receivers then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  have z : (sourceOf i t y).1 % 2 ^ 64 = 0 := by dsimp only; omega
  have e₁ : Fin.ofNat 256 ((sourceOf i t y).1 / 2 ^ 64) = (y.getD 1 []).headD 0 := Fin.ext (by rw [Fin.val_ofNat]; dsimp only; omega)
  have e₂ : Fin.ofNat 256 ((sourceOf i t y).1 / 2 ^ 72) = if i ∈ t.receivers then 1 else 0 := Fin.ext (by
    rw [Fin.val_ofNat, apply_ite Fin.val]; dsimp only; split_ifs <;> simp only [Fin.val_one, Fin.val_zero] <;> omega)
  show pointAt T o s.2.pk (.inl (.inr (.nonce (pointAt T o s.2.pk (.inl (.inr (.draw s.1.2 (sourceOf i t y))))) i ((sourceOf i t y).1 % 2 ^ 64)))) = _
  rw [pk, hedge, at_input (z := .draw (h i) (sourceOf i t y)) rfl (if_pos (by dsimp only; omega)), z, e₁, e₂, at_input (z := .nonce _ i 0) rfl (if_pos ⟨br i, by norm_num⟩)]
  rfl
theorem tag_handed (d) : tagging (handed G key) d = if 6 ≤ d then G.members 1 else everyone (handed G key) := rfl
theorem moved_run (hG : Ready G) (ev : T.Even K) (home : key.committee = 0) (zero : c 0 = keyAndGram (G.params 0).row s) (ch : Chosen T K o h x g A) (ap : Apart T K o x)
    (un : Unfailing K (born G) o h x (partsOne T K o x)) (bears : G.Bears {i | (F i).isSome}) {name w} (bt : Between o S h x F key c name z) (hw : fixed o (keyHash key) = .pure w)
    {y} (hy : y = handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w) (un' : Unfailing K (handed G key) o h x y) (new : ridOf K (handed G key) o h x y ≠ 0) :
    ∃ key' name' c' z', ran o (moving T K F ((key, name), z.d)) z.w = ((), z') ∧ KeyMoved o h x y F key key' name name' c c' z' := by
  let rid := ridOf K (handed G key) o h x y
  have one (i) : (storeOne T K o i S h x).2.pk = keysOf K x ∧ (storeOne T K o i S h x).1.2 = h i := by unfold storeOne; split_ifs <;> exact ⟨rfl, rfl⟩
  obtain ⟨A', mac, mark, hr⟩ := hears_handed (S := S) hG ev ch un home un' rid
  obtain ⟨c', c0, b, P, co⟩ := hand_course hG home g A' rid (c := c) (by rw [zero, keyAndGram, cut_cut, min_self, min_self])
  let key' : KeyInfo := { key with runNo := code rid, committee := 1 }
  have C : Scene T K o h x (handed G key) y rid g A' (fun j => if j ∈ G.members 0 then curve (G.f 0) c (G.point j) else 0) (fun j => curve (G.f 1) c' (G.point j)) key' b P mac mark name
      (fun i => storeOne T K o i S h x) (fun i => ringBrought T K o i h x) (namedOne T K o h x key c name) :=
    ⟨hG, ev, ap, hy ▸ .two key name w home bt.short hw, co, ch.1, fun i m => by have := hr i m; rwa [storeTwo, if_pos m] at this,
      by simp only [fun i => nonce_at (o := o) (t := handed G key) (y := y) ev (one i).1 (one i).2]; rfl, fun i => (one i).1, fun _ => rfl,
      fun i k e (m : i ∈ G.members 0) => by cases e; exact ⟨_, by rw [namedOne, if_pos m, if_pos m, List.lookup_cons_self], (if_pos m).symm⟩,
      fun i e => have m : i ∉ G.members 0 := e.resolve_left nofun; ⟨if_neg m, if_neg m⟩⟩
  have few₀ := bears_of bears fun i => (bt.fell i).1
  obtain ⟨j₀, m₀, s₀⟩ := stands_in hG.1 hG.2.1 (full hG.1 hG.2.1) subset_rfl ((few₀ 0).trans (Nat.le_succ _))
  have filed : Filed z.w name key := bt.tidy.stored j₀ (mem_fallen.not.1 s₀) _ (by rw [(bt.held _).2.1, namedOne, if_pos m₀]; exact List.mem_singleton_self _)
  have none' : Gate (handed G key) rid (asRead z.w).log := fun l i run a u n l' e k mk one => by
    obtain ⟨_, m, -⟩ := read_step.1 (show .step i run a u n ∈ (asRead z.w).log.events from e ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨r, mr, rfl⟩ := bt.tidy.kept _ _ _ _ _ m k mk
    rw [(bt.held _).2.1, namedOne] at mr
    split_ifs at mr
    exacts [(by rw [List.mem_singleton.1 mr, home] at one; cases one), nomatch mr]
  obtain ⟨r, z', name', a, st, sh, sub, f⟩ := turns_run (F := F) (n₀ := 29) (p := 1) (M := fun t r => t = born G ∧ r = 0 ∨ t = handed G key ∧ r = rid) C (fun i => (one i).2) (.inr ⟨rfl, rfl⟩)
    ⟨bt.tidy.anew fun _ _ v => ⟨.inl v, v.2 ▸ new.symm⟩, fun i => ⟨(bt.held i).1, fun q u => (bt.held i).2.2 q (by omega)⟩, fun i => (bt.held i).2.1.trans (List.append_nil _).symm,
      fun _ => ⟨fun i => (bt.held i).2.2 1 one_pos, fun k e => by cases e; exact filed⟩, nofun, nofun, nofun, nofun, nofun, fun _ => ⟨fun _ _ _ _ _ u => by omega, none'⟩⟩ (fun i => (bt.fell i).1) 8 le_rfl
  have held (i) : (z'.held i).1 = storeTwo T K o i S h x y key := (st.store i).1.trans (ite_congr (by simp) (fun _ => rfl) fun _ => rfl)
  have named (i) : (z'.held i).2.named = namedOne T K o h x key c name i ++ if i ∈ G.members 1 then [(name', key', curve (G.f 1) c' (G.point i), ringKept 1 (ringTwo T K o i h x y key))] else [] :=
    (st.named i).trans (congrArg _ (ite_congr (by simp [tag_handed, lastOf]) (fun _ => rfl) fun _ => rfl))
  have old (i) (m : i ∈ G.members 0) : (z'.held i).2.named = [(name, key, curve (G.f 0) c (G.point i), ringKept 0 (ringOne T K o i h x))] := by
    rw [named, namedOne, if_pos m, if_neg (old_new m)]; rfl
  have fresh (i) (m : i ∈ G.members 1) : (z'.held i).2.named = [(name', key', curve (G.f 1) c' (G.point i), ringKept 1 (ringTwo T K o i h x y key))] := by
    rw [named, namedOne, if_neg fun u => old_new u m, if_pos m]; rfl
  have few := bears_of bears fun i => (f i).1
  have late (i) (l : ∀ n ∈ F i, 30 ≤ n) : (z'.w.state i).1 = storeTwo T K o i S h x y key := by
    by_cases u : z'.w.log.Corrupt i
    · obtain ⟨k, a, lt⟩ := (f i).1.1 u
      have := l k a
      rw [((f i).2.2 (k - 29) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact a)).1]
      exact ite_congr (by simp; omega) (fun _ => rfl) fun _ => rfl
    · rw [st.tidy.taken.stands u, held]
  have once (i) : ∀ a ∈ (z'.w.state i).1.2.made, ∀ b ∈ (z'.w.state i).1.2.made, a.1 = b.1 → a.2 = b.2 := made_once (T := T) (K := K) (o := o) (i := i) (S := S) (h := h) (x := x) (y := y) (key := key) hG home _ (by
    by_cases l : ∀ n ∈ F i, 30 ≤ n
    · rw [late i l]; simp
    push Not at l
    obtain ⟨k, a, lt⟩ := l
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
    · rw [(f i).2.1 ((bt.fell i).1.2 ⟨k, a, lt⟩)]; exact List.mem_of_mem_dropLast (bt.fell i).2
    · rw [((f i).2.2 0 (by omega) a).1]; simp)
  have small (i) : ∀ r ∈ (z'.held i).2.named, r.2.1.committee ≤ 1 := fun r m => by
    rw [named, namedOne, List.mem_append] at m
    rcases m with m | m
    · split_ifs at m; exacts [by rw [List.mem_singleton.1 m]; exact home.trans_le zero_le_one, nomatch m]
    · split_ifs at m; exacts [by rw [List.mem_singleton.1 m], nomatch m]
  obtain ⟨j₁, m₁, s₁⟩ := stands_in hG.1 hG.2.2.1 (full hG.1 hG.2.2.1) subset_rfl ((few 1).trans (Nat.le_succ _))
  have filed' : Filed z'.w name' key' := st.tidy.stored j₁ (mem_fallen.not.1 s₁) (name', key', curve (G.f 1) c' (G.point j₁), ringKept 1 (ringTwo T K o j₁ h x y key)) (by rw [fresh j₁ m₁]; exact List.mem_singleton_self _)
  refine ⟨key', name', c', z'.w, ?_, ⟨st.tidy.within hG (name := name) few (fun _ _ => id) small once (let ⟨_, _, _, _, _, m, e⟩ := filed; ⟨_, _, _, _, _, sub.subset m, e⟩),
      st.tidy.within hG (name := name') few (fun _ _ => id) small once filed'⟩,
    ⟨fun t r v => ⟨(st.tidy.marks t r v).imp (·.1) (·.1), fun j => (st.tidy.line j r).1⟩, fun i run r ⟨_, _, m⟩ => st.tidy.mute _ _ _ _ _ m⟩, ⟨rfl, rfl, c0⟩, (st.gone rfl).gate.handover rfl filed'.stored,
    fun i m => ⟨_, st.tidy.taken.stands (mem_fallen.not.1 (mem_sdiff.1 m).2) ▸ old i (mem_sdiff.1 m).1⟩, fun i m => ?_, fun i => ⟨(f i).1, fun n a lo hi => ?_⟩⟩
  · have : runs o (do turns T K 1 (handed G key) (handedParts G (← cohortOf T K 0) name (← cohortOf T K 1) (← look T K (keyHash key))) F 29 8 : Net T K G _) z = (r, z') := by
      rw [runs_then o (runs_cohort bt.shared 0), runs_then o (runs_cohort bt.shared 1), runs_then o (runs_look ..), eval_of hw, ← hy]; exact a
    exact (ran_map ..).trans (congrArg (fun y : Round G × Both T K G => ((), y.2.w)) this)
  · obtain ⟨mi, si⟩ := mem_sdiff.1 m
    have up := mem_fallen.not.1 si
    obtain ⟨_, _, _, a, e₁, e₂⟩ := st.ended rfl i mi up
    refine ⟨st.began (by decide) i mi up, ⟨_, _, _, a, e₁, e₂⟩, _, st.tidy.taken.stands up ▸ fresh i mi, fun j (mj : j ∈ (G.members 1).erase i) => ?_⟩
    have mate : j ∈ mates i (handed G key) := Pairs.mates_handed.2 ((if_pos mi).mpr ⟨ne_of_mem_erase mj, mem_union_right _ (mem_of_mem_erase mj)⟩)
    exact ⟨(if_pos (mem_of_mem_erase mj)).trans (if_pos mate), by rw [st.tidy.taken.stands up, held]; exact (key_handed hG home un' mi mj).1,
      fun l => by rw [late j l]; exact (key_handed hG home un' mi mj).2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 29 + k := ⟨n - 29, by omega⟩
    obtain ⟨-, a₁, a₂⟩ := (f i).2.2 k (by omega) a
    refine ⟨fun v => Nat.add_sub_cancel_left .. ▸ a₂ (by omega) ?_, fun m => ?_⟩
    · rw [tag_handed]; split_ifs
      exacts [v.resolve_right fun v => by omega, mem_union.2 (v.symm.imp_left (·.1))]
    · rw [namedOne, if_neg fun u => old_new u m] at a₁
      exact a₁.trans (by simp [tag_handed, m, lastOf]; omega)
end
attribute [local irreducible] making moving in
theorem movesAcrossFalls : MovesAcrossFalls := fun G hG g s B hs hb => by
  obtain ⟨A, key, c, near, home, fin, zero, co⟩ := key_near hG g hs hb B
  refine ⟨A, key, c, near, fun T K ev => ⟨paced, fun o S h x F ch ap un bears => ?_⟩⟩
  obtain ⟨name, z, r, bt, made⟩ := made_run (S := S) hG ev home fin zero co ch ap un bears
  refine ⟨name, z.d, z.w, mem_of_ran o r, made, fun w hw un' new => ?_⟩
  obtain ⟨key', name', c', z', r', moved⟩ := moved_run hG ev home zero ch ap un bears bt hw rfl un' new
  exact ⟨key', name', c', z', mem_of_ran o r', moved⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
