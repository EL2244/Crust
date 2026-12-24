import MoulinMajority.Proof.CallWalkSeat
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch
variable {G : Setup} {g : Fix'} {z z' : St G} {m : CoordRuns G} {l : Link G} {s : HiddenStore G} {t : Task G} {h : RoundLog G} {i j : Party G}

theorem right_of_forall₂ {α β : Type} {R : α → β → Prop} {P : β → Prop} {l x} (u : List.Forall₂ R l x) (e : ∀ a b, R a b → P b) :
    ∀ b ∈ x, P b := by
  induction u with
  | nil => nofun
  | cons r _ ih => exact List.forall_mem_cons.2 ⟨e _ _ r, ih⟩
def Same (t : Task G) (i : Party G) (b : Message G) (p : Parts G) : Prop := ∀ x ∈ p, match x.1 with
  | .sum _ f => x.2.take 1 ⊆ [pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [pack f b.toCoordinator]
  | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => pack (dealForm t d) (b.deal d j)
  | .packed n => x.2 = (packing t i n b).map fun y => pack [y.1] y.2
  | .list _ | .echo .. => x.2.take 1 ⊆ [pack (x.1.entry t i) (b.entry i)] | _ => True
theorem Wrote.same {b p} (w : Wrote g s l b p) (hi : l.party ∈ l.task.parties) : Same l.task l.party b p := fun ⟨f, x⟩ hx => by
  have := w.2 _ hx
  split_ifs at this with c
  · cases f <;> first | trivial | (cases this; simp [Field.entry]; done) | (obtain ⟨τ, rfl, -⟩ := this; simp)
  · cases this; cases f <;> first | (simp; done) | exact (c (mem_olds.2 hi)).elim
def many (t : Task G) (i : Party G) : ℕ := if i ∈ t.rounders then t.candidates else 0
def cutShow (t : Task G) (w : Party G → Option Bytes) (i : Party G) : List Bytes :=
  pieces (.replicate (many t i + (t.partners i).length) 64) ((w i).getD [])
def keyShown (t : Task G) (w : Party G → Option Bytes) (i j : Party G) : Bytes := (cutShow t w i).getD (many t i + (t.partners i).idxOf j) []
def differs (t : Task G) (h : RoundLog G) (own : Party G → PartyState G) (i : Party G) : ℕ := (List.zipWith (fun s y => ¬ Same t i (s.body (own i)) (y.2.1 i))
  (replayed (t.plan.party t i) (h.map (·.2.2.2))) h).tail.findIdx id
def unbound (l : Link G) (h : RoundLog G) (w : Party G → Option Bytes) (i : Party G) : Coordinator G Bool := do
  let hashes ← (l.task.partners i).mapM fun j => (·.read 0 192) <$>
    gAt "key" (keyShown l.task w i j :: l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ l.task.number))
  pure ((← h.fails l i (((cutShow l.task w i).take (many l.task i)).zipIdx.map .swap)) ∨ hashes ≠ h.octets 1 i)
def unequal (t : Task G) (w : Party G → Option Bytes) : List (Finset (Party G)) := (t.partyList.product t.partyList).filterMap fun (i, j) =>
  if i < j ∧ j ∈ t.partners i ∧ keyShown t w i j ≠ keyShown t w j i then some {i, j} else none
theorem ending_eq (c : Party G → ℕ) : h.discloseAndReplay l c = gather l {} false (fun j => .abort (c j)) >>= fun y =>
    let x := sortMessages l y.1 fun j d => d.length = 64 * (many l.task j + (l.task.partners j).length)
    if x.Nonempty then pure x else l.task.partyList.filterM (unbound l h y.1) >>= fun names =>
      if names ≠ [] ∨ unequal l.task y.1 ≠ [] then pure { blamed := names, disputes := unequal l.task y.1 } else
      (each G.n fun i => if i ∈ l.task.parties then h.own l i ((cutShow l.task y.1 i).take (many l.task i)) (keyShown l.task y.1 i) else pure ⟨0, 0, 0⟩) >>= fun own =>
        pure { blamed := l.task.partyList.filter fun i => differs l.task h own i + 1 < h.length ∧ ∀ j ∈ l.task.parties, differs l.task h own i ≤ differs l.task h own j } := rfl
theorem differs_old {o : Party G → PartyState G} (hi : i ∈ t.parties) : differs t h (fun i => if i ∈ t.parties then o i else ⟨0, 0, 0⟩) i = differs t h o i := by
  simp only [differs, if_pos hi]
theorem partners_symm (b : Batch t) (hi : i ∈ t.parties) (h : j ∈ t.partners i) : i ∈ t.partners j := by
  have nd : t.dealers.Nodup := by obtain ⟨S, key, K, rfl⟩ := b.form; exact (sort_nodup ..).sublist (List.take_sublist ..)
  unfold Task.partners at *
  rw [b.news, List.append_nil] at *
  by_cases a : i ∈ t.dealers ∨ t.slots ≠ 0
  · rw [if_pos a, (show t.partyList.Nodup from sort_nodup ..).mem_erase_iff] at h
    split_ifs with c
    exacts [(List.mem_erase_of_ne h.1.symm).2 (mem_olds.2 hi), (List.mem_erase_of_ne h.1.symm).2 (a.resolve_right fun u => c (.inr u))]
  · rw [if_neg a, nd.mem_erase_iff] at h
    rw [if_pos (.inl h.2)]; exact (List.mem_erase_of_ne h.1.symm).2 (mem_olds.2 hi)
theorem differs_honest {y : Flown G} {B own o m f} (hi : i ∈ t.parties) (u : Hist g t (h ++ [y]) i B own s) (has : Has t i h.length own (o i))
    (fly : (t.plan.party t i).after (gots h) = .send m f) : differs t (h ++ [y]) o i + 1 = (h ++ [y]).length := by
  have e : gots h = (h.map (·.2.2.2)).map fun r => (r, r.list) := by simp [gots]
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  have len := PartySteps.length_sent_of_fly fly
  rw [differs, List.map_append, List.map_singleton, replayed_eq (e ▸ fly), ← e]
  erw [co]
  rw [List.findIdx_eq_length.2 fun x hx => ?_]
  · simp [len, gots_length]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
    rw [List.getElem?_tail] at hn
    obtain ⟨m', y', h1, h2, rfl⟩ := List.getElem?_zipWith_eq_some.1 hn
    obtain ⟨l₁, b, rfl, rfl, -, -, -, -, -, w, a9⟩ := u _ y' h2
    obtain ⟨m₂, f₂, y1, y2⟩ := a9 (Nat.succ_ne_zero n)
    obtain ⟨le, f₃, y3⟩ := PartySteps.sent_get.1 h1
    rw [List.take_append_of_le_length (gots_length ▸ le), gots, List.map_take] at y1
    cases y1.symm.trans y3
    simpa using y2 _ (has.mono (gots_length ▸ le)) ▸ w.same hi
def Mated (t : Task G) (L : Party G → Link G) (z : St G) : Prop := ∀ i ∈ t.parties \ G.corrupt, ∀ j ∈ t.parties \ G.corrupt, j ∈ t.partners i →
  ∃ e, (sh z.2).names[(L i).runs j]? = some e ∧ (sh z.2).names[(L j).runs i]? = some e
theorem Mated.grown {L} (u : Mated t L z) (e : Grown g z z') : Mated t L z' := fun i hi j hj p =>
  (u i hi j hj p).imp fun _ v => ⟨get_of_prefix e.later.names v.1, get_of_prefix e.later.names v.2⟩
theorem apart_links {c : Party G → ℕ} {L : Party G → Link G} (u : ∀ j ∈ t.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).party = j)
    {x : Party G → ByteMove G} (hx : ∀ j e, Holds [e] (x j) → e = c j) : ∀ j ∈ t.parties \ G.corrupt, (∀ e ∈ [c j], e ∈ m.1 ∧ e < z.1.links.length) ∧
      (∀ e, Holds [e] (x j) → e ∈ [c j]) ∧ ∀ j' ∈ t.parties \ G.corrupt, j' ≠ j → ∀ e ∈ [c j'], e ∉ [c j] := fun j hj =>
  ⟨fun e he => List.mem_singleton.1 he ▸ ⟨(u j hj).1, (List.getElem?_eq_some_iff.1 (u j hj).2.1).1⟩,
    fun e he => List.mem_singleton.2 (hx j e he), fun j' hj' ne e he he' => ne (by
      have := (u j' hj').2.1; rw [← List.mem_singleton.1 he, List.mem_singleton.1 he', (u j hj).2.1] at this
      rw [← (u j' hj').2.2, ← Option.some.inj this, (u j hj).2.2])⟩
end MoulinMajority.ByteBlame.Road
