import MoulinHelped.Proof.CallWireRun
noncomputable section
namespace MoulinHelped.Fast.CallWalk
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame MoulinHelped.ByteBlame.Road MoulinHelped.Byte
variable {G : Setup} {g : Fix'} {k : Kit G} {s : Wires G} {σ : Mach G} {l : Link G}

theorem enc_last {a a' b b' : Bytes} (hb : b'.length = b.length) (e : encode [a', b'] = encode [a, b]) : a' = a ∧ b' = b := by
  have split (x y : Bytes) : encode [x, y] = encode [x] ++ encode [y] := List.flatMap_append (xs := [x]) (ys := [y]) ..
  rw [split, split] at e
  have len : (encode [b']).length = (encode [b]).length := by
    simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_append,
      List.length_reverse, le_length, hb]
  obtain ⟨e1, e2⟩ := List.append_inj' e len
  exact ⟨Pure.enc_one e1, Pure.enc_one e2⟩
theorem put_sum {c b} (hc : c < s.links.length) {T : List (Party G)} {f : Form} (F : l.fields = [.sum T f]) (new : l.task.receivers = ∅) :
    Tr k g (l.put c (.sent b)) s σ fun y s' σ' => s'.links = s.links.set c (putLink l b) ∧ σ' = σ ∧ Put g l c (.sent b) y (s', σ') := by
  simp only [Link.put, Link.message]
  refine tr_modify ?_
  have hf : List.filter (fun x => decide (l.party ∈ Field.senders l.task x)) l.fields = if l.party ∈ T then [.sum T f] else [] := by
    rw [F]; by_cases m : l.party ∈ T <;> simp [Field.senders, m]
  rw [hf]
  have at' : (s.links.set c (putLink l b))[c]? = some (putLink l b) := List.getElem?_set_self hc
  by_cases m : l.party ∈ T
  · rw [if_pos m]
    have he : l.entry b (.sum T f) = pure (pack f b.sum) := by simp [Link.entry, new]
    simp only [List.mapM_cons, List.mapM_nil, he, pure_bind, map_pure]
    refine tr_pure ⟨rfl, rfl, at', [(.sum T f, [pack f b.sum])], ⟨by simp [F], fun x mx => ?_⟩, by simp [Road.flat]⟩
    rw [List.mem_singleton.1 mx]
    simp only [Field.senders, m, if_true]
    rfl
  · rw [if_neg m]
    simp only [List.mapM_nil, map_pure]
    refine tr_pure ⟨rfl, rfl, at', [(.sum T f, [])], ⟨by simp [F], fun x mx => ?_⟩, by simp [Road.flat]⟩
    rw [List.mem_singleton.1 mx]
    simp only [Field.senders, m, if_false]
end MoulinHelped.Fast.CallWalk
