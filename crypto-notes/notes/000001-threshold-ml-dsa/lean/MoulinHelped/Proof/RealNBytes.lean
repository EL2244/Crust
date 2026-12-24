import MoulinMajority.Proof.AlgFit
import MoulinHelped.Proof.LinkPureBytes
import MoulinHelped.Proof.RealNSane
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Pure
open MoulinHelped.Approvals (honest)
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {t t' : Task G} {rid rid' y y' : Bytes}
  {past past' : List (Broadcast G)} {r r' : Broadcast G}

def bytesOf (r : Broadcast G) : Bytes := r.aux.map (Fin.ofNat 256)
def listOf (t : Task G) (cs : List ((Field G × Option (Party G)) × Bytes)) (j : Party G) : Vals :=
  ((⟨cs, []⟩ : Cut G).listed j).elim 0 fun y => unpack (y.1.entry t j) y.2
def Parsed (t : Task G) (rid : Bytes) (n : ℕ) (r : Broadcast G) : Prop := (r.sid = fun i : Fin 64 => rid.getD i 0) ∧
  ∃ cs, csOf t (t.rounds.getD n []) (bytesOf r) = some cs ∧ r.list = listOf t cs
inductive Trail (σ : Mach G) (t : Task G) (rid : Bytes) : List (Broadcast G) → Bytes → Prop
  | base : rid.length = 64 → Trail σ t rid [] rid
  | view {past : List (Broadcast G)} {y : Bytes} {r : Broadcast G} {y' : Bytes} : Trail σ t rid past y → Parsed t rid past.length r → Hashed σ "view" [y, bytesOf r] y' → Trail σ t rid (r :: past) y'
theorem Trail.mono (h : Trail σ t rid past y) (u : (lg σ).hashes ⊆ (lg σ').hashes) : Trail σ' t rid past y := by
  induction h with
  | base a => exact .base a
  | view _ b c ih => exact .view ih b (u c)
theorem Trail.rid_len (h : Trail σ t rid past y) : rid.length = 64 := by
  induction h with
  | base a => exact a
  | view _ _ _ ih => exact ih
theorem chain_trail (F : Firm k g s σ) {p nb n tr st} (h : Chain g s σ t p nb rid y n tr st past) (z : Plain ⟨t, past⟩)
    (plain : ∀ S key K, t ≠ .batch S key K) :
    Trail σ t rid past y ∧ past.length = n ∧ tr = 0 := by
  induction h with
  | base a b => exact ⟨.base (hashed_length F b), rfl, rfl⟩
  | pass _ hk => obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk; exact absurd rfl (plain _ _ _)
  | wave ts msg _ _ _ c => exact (c (List.map_eq_nil_iff.1 (z _ List.mem_cons_self))).elim
  | @view t y y' n tr st past _ i live taken cs common nonces a b c d _ ih =>
    obtain ⟨u, rfl, rfl⟩ := ih (fun x m => z x (List.mem_cons_of_mem _ m)) plain
    obtain rfl := c.plain
    have e : bytesOf (commonAt g i t ⟨cs, []⟩ (past.length + 1) rid common nonces) = common := by
      simp [bytesOf, commonAt, Link.common, comp_def]
    refine ⟨.view u ⟨rfl, cs, ?_, rfl⟩ (e.symm ▸ c.2), rfl, rfl⟩
    rw [marked, e, ← b, fieldsAt, if_pos rfl]
theorem Trail.same (F : Firm k g s σ) (h : Trail σ t rid past y) (h' : Trail σ t' rid past' y')
    (e : past.map bytesOf = past'.map bytesOf) : y = y' := by
  induction h generalizing past' y' with
  | base a =>
    cases h' with
    | base => rfl
    | view => cases e
  | view _ _ c ih =>
    cases h' with
    | base => cases e
    | view a' _ c' =>
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      obtain rfl := ih a' e₂
      exact hashed_fun F c (e₁ ▸ c')
theorem Trail.first (h : Trail σ t rid past y) : ∀ r ∈ past.getLast?, r.sid = fun i : Fin 64 => rid.getD i 0 := by
  induction h with
  | base => nofun
  | @view past _ r _ a b _ ih =>
    cases past with
    | nil => intro _ u; cases u; exact b.1
    | cons x l => simpa only [List.getLast?_cons_cons] using ih
theorem rid_ext (a : rid.length = 64) (a' : rid'.length = 64)
    (e : (fun i : Fin 64 => rid.getD i 0) = fun i : Fin 64 => rid'.getD i 0) : rid = rid' :=
  List.ext_getElem (a.trans a'.symm) fun n u u' => by simpa [u, u'] using congrFun e ⟨n, a ▸ u⟩

theorem map_of_forall₂ {ι β : Type} [Inhabited β] {P : ι → β → Prop} {S : List ι} {p : List β} (h : List.Forall₂ P S p) (nd : S.Nodup) :
    ∃ b : ι → β, p = S.map b ∧ ∀ j ∈ S, P j (b j) := by
  induction h with
  | nil => exact ⟨default, rfl, nofun⟩
  | @cons i x S p u _ ih =>
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨b, rfl, v⟩ := ih nd
    have off (j) (m : j ∈ S) : update b i x j = b j := update_of_ne (fun c : j = i => n (c ▸ m)) ..
    refine ⟨update b i x, by rw [List.map_cons, update_self, List.map_congr_left off], fun j m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [by rwa [update_self], off j m ▸ v j m]
theorem echo_bytes {name S to' a b common cs} (nd : S.Nodup) (h : csOf t [.echo name S to' a b] common = some cs) :
    common = S.flatMap fun j => pack ((Field.echo name S to' a b).entry t j) (listOf t cs j) := by
  obtain ⟨p, u, rfl⟩ := Option.map_eq_some_iff.1 h
  have z {β : Type} (L : List (Party G)) (x : Party G → β) : (L.map some ++ [none]).zip (L.map x) = L.map fun j => (some j, x j) := by
    induction L <;> simp_all
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, z, List.map_map, comp_def] at u ⊢
  obtain ⟨rfl, v⟩ := Byte.cut_sound _ _ _ u
  obtain ⟨x, rfl, w⟩ := map_of_forall₂ (List.forall₂_map_left_iff.1 v) nd
  rw [List.zip_map', ← List.flatMap_def]
  refine List.flatMap_congr fun j m => ?_
  unfold listOf Cut.listed
  rcases e : List.find? _ (S.map fun j => ((Field.echo name S to' a b, some j), x j)) with _ | y
  · exact absurd (by simp) (List.find?_eq_none.1 e _ (List.mem_map_of_mem m))
  · obtain ⟨j', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    obtain rfl : j' = j := by simpa using List.find?_some e
    have := (w j' m).2
    rw [List.drop_of_length_le ((w j' m).1.trans (Nat.add_zero _)).le, List.append_nil] at this
    exact this
theorem last_bytes (ok : t.Ok) {n} (l : n + 1 = lastAt t) (h : Parsed t rid n r) (h' : Parsed t rid' n r')
    (e : ∀ j ∈ t.testers, r.list j = r'.list j) : bytesOf r = bytesOf r' := by
  obtain ⟨-, cs, u, v⟩ := h
  obtain ⟨-, cs', u', v'⟩ := h'
  obtain ⟨name, to', a, b, f⟩ : ∃ name to' a b, t.rounds.getD n [] = [.echo name (t.testers.sort (· ≤ ·)) to' a b] := by
    cases t with
    | keygen ρ => obtain rfl : n = 30 := Nat.succ.inj l; exact ⟨_, _, _, _, by rw [Task.testers, if_pos (by rfl)]; rfl⟩
    | batch => cases l
    | reshare =>
      obtain rfl : n = 7 := Nat.succ.inj l
      exact ⟨_, _, _, _, by rw [Task.testers, if_neg (by exact Finset.Nonempty.ne_empty ok.2.2.2.2.2)]; rfl⟩
  rw [f] at u u'
  rw [echo_bytes (sort_nodup ..) u, echo_bytes (sort_nodup ..) u']
  exact List.flatMap_congr fun j m => by rw [← v, ← v', e j ((mem_sort _).1 m)]
theorem fit_honest (hG : G.Ok) {ρ} {S : Finset (Party G)} (sub : S ⊆ G.members ρ) (big : G.minBatch ρ ≤ #S) {l l' : Party G → Vals}
    (h : (fit G.point S (G.f ρ) l).isSome) (h' : (fit G.point S (G.f ρ) l').isSome) (e : ∀ j ∈ S \ G.corrupt, l j = l' j) : ∀ j ∈ S, l j = l' j := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨mono, few, size⟩ := hG.2 ρ
  have count : G.f ρ + 1 ≤ #(S \ G.corrupt) := by
    have a := card_sdiff_add_card_inter S G.corrupt
    have b : #(S ∩ G.corrupt) ≤ #(G.members ρ ∩ G.corrupt) := card_le_card (inter_subset_inter_right sub)
    have := le_max_right (G.threshold ρ) (2 * G.f ρ + 1); unfold Setup.minBatch at big; omega
  have := fit_agree (mono.injOn.mono (coe_subset.2 sub)) (fun j _ => (hG.1 j).2) hc sdiff_subset count
    fun j m => (e j m).trans (fit_spec hc' j (mem_sdiff.1 m).1)
  intro j m
  rw [fit_spec hc j m, fit_spec hc' j m]
  exact sum_congr rfl fun i u => by rw [this i (by simpa [Nat.lt_succ_iff] using u)]
theorem fits_honest (hG : G.Ok) (ok : t.Ok) (z : t.attempts = 0) {l l' : Party G → Vals} (h : Fits t l) (h' : Fits t l')
    (e : ∀ j ∈ t.testers \ G.corrupt, l j = l' j) : ∀ j ∈ t.testers, l j = l' j := by
  cases t with
  | keygen ρ =>
    have ne : (G.members ρ).Nonempty := ok.2.1
    exact fit_honest hG subset_rfl ((hG.2 ρ).2.2.resolve_left ne.ne_empty).2.1 h h' e
  | batch S key K => have : 4 ≤ K.attempts := ok.2.2.2.1; have : K.attempts = 0 := z; omega
  | reshare S key ρ =>
    have ne : (G.members ρ).Nonempty := ok.2.2.2.2.2
    unfold Fits Task.testers at *
    rw [if_neg (by exact ne.ne_empty)] at *
    exact fit_honest hG subset_rfl ((hG.2 ρ).2.2.resolve_left ne.ne_empty).2.1 h h' e
end MoulinHelped.ByteMove.Tie
