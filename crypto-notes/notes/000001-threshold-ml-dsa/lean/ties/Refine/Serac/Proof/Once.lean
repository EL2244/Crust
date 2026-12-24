import Refine.Serac.Proof.Once.Pass
import Refine.Serac.Proof.Once.Cases
import Refine.Serac.Proof.Lengths
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Memory Signing
open serac.party (Party Approval)
open Refine.NunatakCores (Ident Stand out out_map mem_out mem_out_of_ne not_mem_out need)
open Common (Bytes)

variable {j i : ℕ} {w : Option order.Order} {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State}
  {a : Opened Flying} {x : Flying} {b : Bytes}
namespace Once
theorem keys_fly (x : Flying) : (fly σ i x).mem.keys = σ.mem.keys := by
  refine List.ext_getElem? fun k => ?_
  simp only [keys, fly, List.getElem?_map, List.getElem?_modify]
  cases σ.mem.attempts[k]? <;> simp
  split <;> rfl
theorem mem_fly (ha : σ.mem.attempts[i]? = some a) {y : Opened Flying} (hy : y ∈ (fly σ i x).mem.attempts) :
    y = { a with flight := some x } ∨ ∃ k ≠ i, σ.mem.attempts[k]? = some y := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
  by_cases c : k = i
  · subst c
    exact .inl (by simpa [fly, ha] using hk.symm)
  · exact .inr ⟨k, c, by simpa [fly, List.getElem?_modify_ne _ _ (Ne.symm c)] using hk⟩
theorem alone (h : σ.mem.Apart) (ha : σ.mem.attempts[i]? = some a) {y : Opened Flying} (hy : y ∈ (fly σ i x).mem.attempts) (e : y.key = a.key) :
    y.flight = some x := by
  rcases mem_fly ha hy with rfl | ⟨k, c, hk⟩
  · rfl
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
    exact (c ((List.Nodup.getElem_inj_iff h.2.2.2.1 (hi := by simpa [keys] using hk') (hj := by simpa [keys] using hi)).1
      (by simpa [keys] using e))).elim
theorem tidy_fly (t : Tidy j σ.mem w) (ha : σ.mem.attempts[i]? = some a) (x : Flying) : Tidy j (fly σ i x).mem w := by
  refine ⟨?_, fun y hy => ?_, fun h hh z e => ?_, t.locked, t.held, t.pool⟩
  · have := t.apart
    unfold Apart at this ⊢
    rwa [keys_fly]
  · rcases mem_fly ha hy with rfl | ⟨k, -, c⟩
    exacts [t.serve a (List.mem_of_getElem? ha), t.serve y (List.mem_of_getElem? c)]
  · obtain ⟨y, hy, c⟩ := t.bound h hh z e
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    refine ⟨if i = k then { y with flight := some x } else y, List.mem_of_getElem? (i := k) (by simp [fly, List.getElem?_modify, hk]), ?_⟩
    split <;> exact c
theorem close_lists (σ : State) (i : ℕ) : (close σ i).mem.names = σ.mem.names ∧ (close σ i).mem.kits = σ.mem.kits ∧
    (close σ i).mem.pools = σ.mem.pools := by
  change (σ.mem.close i).names = _ ∧ (σ.mem.close i).kits = _ ∧ (σ.mem.close i).pools = _
  cases c : σ.mem.attempts[i]? with
  | none => rw [close_none c]; exact ⟨rfl, rfl, rfl⟩
  | some a => rw [close_eq c]; simp [names, Function.comp_def]

/-- The state before the attempt is closed or flies on. -/
structure Spent (P : Party) (j : ℕ) (w) (σ : State) (a : Opened Flying) (x : Flying) (good : Prop) (κ) (σ2 : State) : Prop where
  tidy : Tidy j σ2.mem w
  attempts : σ2.mem.attempts = σ.mem.attempts
  lists : σ2.mem.names ⊆ σ.mem.names ∧ σ2.mem.kits ⊆ σ.mem.kits ∧ σ2.mem.pools = σ.mem.pools ∧ σ2.failed = σ.failed
  count : σ2.releases = σ.releases + if ∃ h ∈ σ.mem.items, partOf h.item = 0 ∧ h.id ∉ σ2.mem.names then 1 else 0
  item : good → x.sent + 1 ≤ stages P.share.group.profile + 1 → ∃ h ∈ σ.mem.items,
    a.names[(x.sent + 1) % (stages P.share.group.profile + 1)]? = some h.id ∧
      partOf h.item = (x.sent + 1) % (stages P.share.group.profile + 1) ∧ h.id ∉ σ2.mem.names
  kit : good → x.sent + 1 = stages P.share.group.profile → ∃ y ∈ σ.mem.kits, y.1 ∉ σ2.mem.kits.map (·.1) ∧ y.2.signers.val = a.signers ∧ κ = some y
  same : stages P.share.group.profile ≤ x.sent → κ = x.kit
theorem advanced {good : Prop} (t : Tidy j σ.mem w) (ha : σ.mem.attempts[i]? = some a) (h : Advanced P σ i a x good σ') :
    ∃ κ σ2, Spent P j w σ a x good κ σ2 ∧ (σ' = close σ2 i ∨ x.sent + 1 ≠ lastStep P.share.group.profile ∧
      ∃ x', σ' = fly σ2 i x' ∧ x'.message = x.message ∧ x'.sent = x.sent + 1 ∧ x'.waits = true ∧ x'.kit = κ) := by
  obtain ⟨σ1, σ2, κ, h1, h2, h3⟩ := h
  refine ⟨κ, σ2, ?_, h3⟩
  have one : Tidy j σ1.mem w ∧ σ1.mem.attempts = σ.mem.attempts ∧ σ1.mem.items = σ.mem.items ∧ σ1.mem.kits ⊆ σ.mem.kits ∧
      σ1.mem.pools = σ.mem.pools ∧ σ1.failed = σ.failed ∧ σ1.releases = σ.releases ∧
      (good → x.sent + 1 = stages P.share.group.profile → ∃ y ∈ σ.mem.kits, y.1 ∉ σ1.mem.kits.map (·.1) ∧ y.2.signers.val = a.signers ∧ κ = some y) ∧
      (stages P.share.group.profile ≤ x.sent → κ = x.kit) := by
    rcases h1 with ⟨rfl, c, d⟩ | ⟨c, k, y, e1, e2, e3, rfl⟩
    · exact ⟨t, rfl, rfl, fun _ u => u, rfl, rfl, rfl, fun g u => (c g u).elim, fun _ => d⟩
    · refine ⟨t.kit k, rfl, rfl, fun _ => mem_out, rfl, rfl, rfl, fun _ _ => ⟨y, List.mem_of_getElem? e2, ?_, e3, e1⟩, fun u => by omega⟩
      rw [← out_map]
      exact not_mem_out (by simp [e2]) t.apart.2.1
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := one
  rcases h2 with ⟨rfl, c⟩ | ⟨c, h, m, e, rfl⟩
  · refine ⟨o1, o2, ⟨by simp [names, o3], o4, o5, o6⟩, ?_, fun g u => by have := c g; omega, o8, o9⟩
    rw [o7, if_neg, Nat.add_zero]
    rintro ⟨h, hh, -, d⟩
    exact d (List.mem_map_of_mem (o3 ▸ hh))
  · have t2 := o1.spend e
    obtain ⟨a', k, e1, e2, -, e3, -, rfl⟩ := spend_some e
    cases (o2 ▸ ha).symm.trans e1
    have hh := List.mem_of_getElem? e3
    have gone : h.id ∉ (σ1.mem.erase k).names := by
      simp only [names, erase, ← out_map]
      exact not_mem_out (by simp [e3]) o1.apart.1
    have part := (o1.serve a (List.mem_of_getElem? e1) h hh _ e2).1
    refine ⟨t2, o2, ⟨fun y hy => ?_, o4, o5, o6⟩, ?_, fun _ _ => ⟨h, o3 ▸ hh, e2, part, gone⟩, o8, o9⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact List.mem_map_of_mem (o3 ▸ mem_out hu)
    · rw [o7]
      refine congrArg _ (if_congr ⟨fun d => ⟨h, o3 ▸ hh, by rw [part, d, Nat.mod_self], gone⟩, fun ⟨u, hu, d, g⟩ => ?_⟩ rfl rfl)
      by_contra n
      obtain rfl : u = h := by
        by_contra v
        exact g (List.mem_map_of_mem (mem_out_of_ne e3 (o3 ▸ hu) v))
      rw [part, Nat.mod_eq_of_lt (by omega)] at d
      omega

theorem entry_tidy {r} (f : σ.failed = false) (t : Tidy j σ.mem w) (e : entry P A secrets σ b = some (r, σ')) :
    Tidy j σ'.mem (if σ'.failed then none else w) ∧ ∀ y, r = .ok y → σ'.failed = false := by
  have keep {s : State} (u : Tidy j s.mem w) (v : s.failed = false) : Tidy j s.mem (if s.failed then none else w) ∧ ∀ y, r = .ok y → s.failed = false :=
    ⟨by simpa [v] using u, fun _ _ => v⟩
  rcases entry_cases e with ⟨-, rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨i, a, x, x', ha, -, rfl, -⟩⟩ | ⟨i, a, ha, -, ⟨-, -, x', rfl, -⟩ | ⟨x, -, -, -, h⟩⟩
  · exact keep t f
  · exact keep (t.close i) f
  · exact ⟨Tidy.empty, fun y u => (c y u).elim⟩
  · exact keep (tidy_fly t ha x') f
  · exact keep (tidy_fly t ha x') f
  · obtain ⟨κ, σ2, s, rfl | ⟨-, x', rfl, -⟩⟩ := advanced t ha h
    · exact keep (s.tidy.close i) (s.lists.2.2.2.trans f)
    · exact keep (tidy_fly s.tidy (s.attempts ▸ ha) x') (s.lists.2.2.2.trans f)
theorem entries_tidy : ∀ n (σ : State) b sent {r σ'}, σ.failed = false → Tidy j σ.mem w → entries P A secrets n σ b sent = some (r, σ') →
    Tidy j σ'.mem (if σ'.failed then none else w)
  | n, σ, [], _, _, _, f, t, e => by
    rw [entries] at e
    cases e
    simpa [f] using t
  | 0, σ, _ :: _, _, _, _, f, t, e => by
    rw [entries] at e
    · cases e
      simpa [f] using t.closeFlights
    · nofun
  | n + 1, σ, _ :: _, _, _, _, f, t, e => by
    rw [entries] at e
    · obtain ⟨⟨r, s⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨u, v⟩ := entry_tidy f t e1
      cases r with
      | ok y => exact entries_tidy n s _ _ (v y rfl) (by simpa [v y rfl] using u) e
      | error _ => cases e; exact u.closeFlights
    · nofun
theorem admitted_ok {b s q o places} (e : admitted P b = .ok (s, q, o, places)) : placesOf P o = .ok places := by
  unfold admitted at e
  iterate 8 obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, c, e⟩ := bind_ok e
  cases e
  exact c
theorem unnamed {o : order.Order} (h : ∀ τ all, o.task ≠ .Attempts τ all) : named o = [] := by
  unfold named
  split
  exacts [(h _ _ ‹_›).elim, rfl]
end Once
open Once

namespace Proof
theorem staysTidy_holds : StaysTidy := by
  intro P j m
  have flights w : Tidy j (memory flying P.pool) w ↔ Tidy j m w := by rw [memory_eq_map]; exact Tidy.map _
  refine ⟨flights, fun b s q o places t e => ?_, fun o g t hg => ⟨fun n pool l y c e => ?_, fun n l β y c e => ?_⟩,
    fun A secrets b w => ⟨fun σ r σ' f t e => (entry_tidy f t e).1, fun r σ t e => ?_⟩⟩
  · have e := admitted_ok e
    unfold placesOf at e
    dsimp only at e
    split at e
    · split at e
      · cases e
      · exact t.lock (orElse_ok e) fun n g c => by simp_all
    · obtain ⟨_, -, e⟩ := bind_ok e
      obtain ⟨_, d, e⟩ := bind_ok e
      cases e
      refine t.lock (by rw [unnamed (by simp_all)]; rfl) fun n g c => ?_
      obtain ⟨i, hi, x, hx, u⟩ := need_ok d g (by simp_all)
      obtain ⟨y, hy, v⟩ := pool_some hi
      cases (Option.mem_def.1 hx).symm.trans hy
      exact ⟨x.2.2, by rw [← v, ← u]; exact List.mem_of_getElem? hx⟩
    · cases e
      exact t.lock (by rw [unnamed (by simp_all)]; rfl) fun n g c => by simp_all
  · have u := t.idle fun o' ho => by cases ho; exact unnamed (by simp [c])
    unfold holdNonces at e
    dsimp only at e
    split at e
    · cases e
      exact ⟨u.nonces hg l pool, fun _ _ d => (d ‹_›).elim⟩
    split at e
    · rename_i x d
      obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      refine ⟨u, fun v hv _ => ?_⟩
      cases hv
      rw [Option.bind_some] at d
      obtain ⟨i, hi, hx⟩ := Option.bind_eq_some_iff.1 d
      obtain ⟨y, hy, f⟩ := pool_some hi
      cases hx.symm.trans hy
      obtain ⟨β, hβ⟩ := t.pool o rfl n v c
      cases List.inj_on_of_nodup_map t.apart.2.2.1 (List.mem_of_getElem? hx) hβ f
      exact ⟨β, hβ, e1⟩
    · rename_i d
      cases e
      refine ⟨u, fun v hv _ => ?_⟩
      cases hv
      obtain ⟨β, hβ⟩ := t.pool o rfl n v c
      cases f : m.pool (bytes v.val) with
      | none => exact (lastOf_none f _ hβ rfl).elim
      | some i =>
        obtain ⟨y, hy, -⟩ := pool_some f
        rw [Option.bind_some, f, Option.bind_some, Option.mem_def.1 hy] at d
        cases d
  · have u := t.idle fun o' ho => by cases ho; exact unnamed (by simp [c])
    have k : ∀ x ∈ m.kits.map (·.1), x.1 ≠ g := fun x hx => hg.2.1 x (List.mem_append_left _ (List.mem_append_right _ hx))
    have v := u.pools hg.2.2 (o.signers.val, β)
    unfold holdKits at e
    dsimp only at e
    split at e <;> split at e
    · cases e; exact v.kits k l
    · cases e; exact u.kits k l
    · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact v
    · cases e; exact u
  · unfold signs at e
    dsimp only at e
    split at e
    · exact entries_tidy _ _ _ _ rfl ((flights w).2 t) e
    · cases e
      exact ((flights w).2 t).closeFlights

theorem once_holds : Once := by
  intro P A secrets σ b r σ' j w m m' last f t e
  have stay {y : Opened Flying} (hy : y ∈ m.attempts) : ∃ a ∈ m.attempts, y = { a with flight := y.flight } ∧ match a.flight with
      | none => ∀ x' ∈ y.flight, (b.getD 0 0).val = 0 ∧ x'.message = bytes A.message.val ∧ x'.sent = 0
      | some x => ∃ x' ∈ y.flight, x'.message = x.message ∧ x.sent ≤ x'.sent ∧ (last ≤ x.sent → x'.kit = x.kit) :=
    ⟨y, hy, rfl, by cases y.flight <;> simp⟩
  have kept {s : State} (e1 : s.releases = σ.releases) (e2 : s.failed = true ∨ s.mem.names = m.names) :
      s.releases = σ.releases + if s.failed = false ∧ ∃ h ∈ m.items, partOf h.item = 0 ∧ h.id ∉ s.mem.names then 1 else 0 := by
    rw [e1, if_neg, Nat.add_zero]
    rintro ⟨c, h, hh, -, d⟩
    exact e2.elim (by simp [c]) fun u => d (u ▸ List.mem_map_of_mem hh)
  rcases entry_cases e with ⟨q, h⟩ | ⟨i, a, ha, s, ⟨k, n, x', rfl, h1, h2, h3⟩ | ⟨x, hx, h1, h2, h⟩⟩
  · suffices s : _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, fun _ _ c d => (d (q _ _ c)).elim⟩
    rcases h with rfl | ⟨i, rfl⟩ | ⟨-, rfl⟩ | ⟨i, a, x, x', ha, hx, rfl, h1, h2, h3⟩
    · exact ⟨fun _ u => u, fun _ u => u, fun _ u => u, fun _ => stay, kept rfl (.inr rfl)⟩
    · obtain ⟨c1, c2, c3⟩ := close_lists σ i
      exact ⟨fun _ u => c1 ▸ u, fun _ u => c2 ▸ u, fun _ u => c3 ▸ u, fun _ hy => stay ((close_below _ i).subset hy), kept rfl (.inr c1)⟩
    · exact ⟨List.nil_subset _, List.nil_subset _, List.nil_subset _, nofun, kept rfl (.inl rfl)⟩
    · refine ⟨fun _ u => u, fun _ u => u, fun _ u => u, fun y hy => ?_, kept rfl (.inr rfl)⟩
      rcases mem_fly ha hy with rfl | ⟨_, -, c⟩
      · exact ⟨a, List.mem_of_getElem? ha, rfl, by rw [hx]; exact ⟨x', rfl, h1, h2.ge, fun _ => h3⟩⟩
      · exact stay (List.mem_of_getElem? c)
  · refine ⟨fun _ u => u, fun _ u => u, fun _ u => u, fun y hy => ?_, kept rfl (.inr rfl), fun _ _ _ _ => ⟨a, List.mem_of_getElem? ha, s, ?_⟩⟩
    · rcases mem_fly ha hy with rfl | ⟨_, -, c⟩
      · exact ⟨a, List.mem_of_getElem? ha, rfl, by rw [n]; rintro _ ⟨⟩; exact ⟨k, h1, h2⟩⟩
      · exact stay (List.mem_of_getElem? c)
    · rw [n]
      refine ⟨nofun, fun y hy c => ⟨x', alone t.apart ha hy c, h1, h2, h3⟩, nofun, nofun, fun c => ?_⟩
      unfold lastStep at c
      split at c <;> simp at c
  · obtain ⟨κ, σ2, u, v⟩ := advanced t ha h
    have ha2 : σ2.mem.attempts[i]? = some a := u.attempts ▸ ha
    have lists : m'.names = σ2.mem.names ∧ m'.kits = σ2.mem.kits ∧ m'.pools = σ2.mem.pools ∧ σ'.releases = σ2.releases ∧ σ'.failed = σ2.failed := by
      rcases v with rfl | ⟨-, x', rfl, -⟩
      · obtain ⟨c1, c2, c3⟩ := close_lists σ2 i
        exact ⟨c1, c2, c3, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := lists
    have own : ∀ y ∈ m'.attempts, y.key = a.key → x.sent + 1 ≠ lastStep P.share.group.profile ∧
        ∃ x', y.flight = some x' ∧ x'.message = x.message ∧ x'.sent = x.sent + 1 ∧ x'.waits = true ∧ x'.kit = κ := fun y hy c => by
      rcases v with rfl | ⟨d, x', rfl, g⟩
      · exact (close_key u.tidy.apart ha2 (c ▸ List.mem_map_of_mem hy)).elim
      · exact ⟨d, x', alone u.tidy.apart ha2 hy c, g⟩
    refine ⟨c1 ▸ u.lists.1, c2 ▸ u.lists.2.1, fun _ d => (c3.trans u.lists.2.2.1) ▸ d, fun y hy => ?_, ?_, fun _ _ g _ => ⟨a, List.mem_of_getElem? ha, s, ?_⟩⟩
    · rcases v with rfl | ⟨-, x', rfl, g1, g2, -, g4⟩
      · exact stay (u.attempts ▸ (close_below _ i).subset hy)
      · rcases mem_fly ha2 hy with rfl | ⟨_, -, c⟩
        · exact ⟨a, List.mem_of_getElem? ha, rfl, by rw [hx]; exact ⟨x', rfl, g1, by omega, fun c => g4.trans (u.same c)⟩⟩
        · exact stay (u.attempts ▸ List.mem_of_getElem? c)
    · rw [c4, c5, u.lists.2.2.2, f, c1, u.count]
      simp only [true_and]
      rfl
    · rw [hx, c1, c2]
      refine ⟨by rintro _ ⟨⟩; exact ⟨h1, h2⟩, fun y hy c => ?_, fun _ c => u.item ⟨_, g⟩ c, fun _ c => ?_, fun c d => ?_⟩
      · obtain ⟨-, x', d1, d2, d3, d4, -⟩ := own y hy c
        exact ⟨x', d1, d2.trans h1, d3, d4⟩
      · obtain ⟨y, d1, d2, d3, d4⟩ := u.kit ⟨_, g⟩ c
        refine ⟨y, d1, d2, d3, fun z hz c x' hx' => ?_⟩
        obtain ⟨-, x'', d5, -, -, -, d6⟩ := own z hz c
        cases d5.symm.trans hx'
        exact d6.trans d4
      · obtain ⟨y, hy, d⟩ := List.mem_map.1 d
        exact (own y hy d).1 c

theorem deposit_length {sh layer S pool y x b} (e : deposit sh layer S pool y x = some b) : b.length = bothBytes (x.p.length, x.k.length) := by
  obtain ⟨z, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨c, d⟩ := Lengths.fold_keeps (fun z : Both => z.p.length = x.p.length ∧ z.k.length = x.k.length)
    (fun _ _ _ i e => ⟨(Lengths.shift_length e).1.trans i.1, (Lengths.shift_length e).2.trans i.2⟩) _
    (b := x.scale _) ⟨List.length_map _, List.length_map _⟩ e1
  rw [Both.write, List.length_append, Lengths.sixes_length, Batch.length_flatMap Batch.kBytes_length, c, d]
  rfl
theorem flatten_length {α : Type} {f : α → Option Bytes} {n : ℕ} {l : List α} {r} (e : l.mapM f = some r) (h : ∀ a ∈ l, ∀ b ∈ f a, b.length = n) :
    r.flatten.length = l.length * n := by
  rw [List.length_flatten, List.map_congr_left (g := fun _ => n) fun b hb => let ⟨a, ha, c⟩ := (Tidy.mapM_mem e).2 b hb; h a ha b c]
  simp [Lengths.options_length e]
theorem deposited_holds : Deposited := by
  intro sh layer S pool β p h k
  refine ⟨fun kits hk b e => ?_, fun g l j hl b e => ?_⟩
  · obtain ⟨head, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rest, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [List.length_append, deposit_length e1, flatten_length (n := bothBytes (1 + T p, 63 + T p)) e2 fun x hx b c => ?_, List.length_zipIdx]
    · simp [atPool, resPs, h.gamma.1]
    · have := (hk _ (List.fst_mem_of_mem_zipIdx hx)).factors.1
      rw [tagging, if_pos k] at this
      rw [deposit_length c]
      simp [atKit, nats, this, Nat.add_comm]
  · obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [flatten_length (n := bothBytes (256, 0)) e1 fun x hx b c => ?_, List.length_zipIdx]
    rw [deposit_length c]
    simp [atNonce, resPs, (hl _ (List.fst_mem_of_mem_zipIdx hx)).u.1]
end Proof

end Refine.Serac
