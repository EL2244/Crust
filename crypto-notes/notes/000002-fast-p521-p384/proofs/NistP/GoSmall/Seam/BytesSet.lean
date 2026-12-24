import NistP.GoSmall.Seam.BytesSites
/-! # Numbers from bytes, and bytes from numbers -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem bytes_mem (h : Pair C F) : C.bytes = 48 ∨ C.bytes = 66 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- Nine words from n bytes. -/
theorem via_bytes {name args f rel ins nm n} {g : Given} {s : St (impl h lanes)} {Q} (act : ActsOn (Text.bits.program arm) (fn nm [.o 9, .i n 1]) Q (Rel.flat C.toParams F rel)) (n0 : 0 < n)
    (hg : (∃ a, g = bytesAt a n ∧ (s.env a).asBytes.length = n) ∨ ∃ l, g = itemsAt l 1 ∧ l.length = n) (x : ∀ z, g.input s.mem s.env z n = (List.map (·.read s.mem s.env) ins).flatten) (q : Q (List.map (In.read s.mem s.env) ins).flatten)
    (hr : ∀ x y, Rel.holds C.toParams F rel x y = Rel.flat C.toParams F rel x.flatten y.flatten) (hd : ∀ y, rel.data y = .num (val 64 y)) :
    Sized s.env [resultAt f, g] ∧ Via (target arm b) (pkg arm) (Text.bits.program arm) (key nm none []) ⟨name, args, f, 1⟩ ⟨rel, ins, [], 9, []⟩ s [resultAt f, g] none := by
  refine ⟨?_, _, _, fun _ => (List.map (·.read s.mem s.env) ins).flatten, fun o => o 0, [], ?_, fun X _ _ => ⟨_, key_none _, rfl, .on act X, ?_, fun z => by simp [fn, inputs, width, x, List.zipIdx_cons],
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, resultAt, Given.runs, List.zipIdx_cons]⟩, fun _ => q, fun t _ o v r c =>
      post_one (by simpa [resultAt, Given.bytes] using c.length 0 _ rfl) (fun a => c.rest a nofun) ?_ (by simpa [hr] using r)⟩
  · rcases hg with ⟨a, rfl, l⟩ | ⟨a, rfl, l⟩ <;> simp [Sized, resultAt, bytesAt, itemsAt, Given.bytes, Given.elements, Given.length, value, l]
  · rcases hg with ⟨a, rfl, l⟩ | ⟨a, rfl, l⟩ <;> simp [resultAt, bytesAt, itemsAt]
  · rcases hg with ⟨a, rfl, l⟩ | ⟨a, rfl, l⟩ <;> matched''
  · rcases hg with ⟨a, rfl, l⟩ | ⟨a, rfl, l⟩ <;> simp [c.env, hd, resultAt, bytesAt, itemsAt, Given.named, List.zipIdx_cons]

theorem lay_two {env f} {g : Given} (hg : (∃ a n, g = bytesAt a n) ∨ ∃ l, g = itemsAt l 1) : Layable env [resultAt f, g] := by
  rcases hg with ⟨a, n, rfl⟩ | ⟨l, rfl⟩ <;>
    exact ⟨placed_runs (by simp [resultAt, bytesAt, itemsAt]) (by simp [resultAt, bytesAt, itemsAt, Given.data, Given.pointer]), by simp [resultAt, bytesAt, itemsAt, Given.length]⟩

theorem bound_set {c n args f g} (hn : n ∈ [33, 48, 66]) (e : ∀ k, give false k (arr n 8) (cut 8) args = some (g, [])) :
    Bound c (pkg arm) s!"setBytes{n}" none ⟨[0], false, none, "self"⟩ ⟨"words.setBytes", args, f, 1⟩ [resultAt f, g] none :=
  (sited_set arm c n hn).bound (k := ⟨_, _, _, _⟩) (g := [(0, resultAt f), (1, g)]) (n := f + 1) (by simp [hand, twoSite, e, resultAt, List.zipIdx_cons]) rfl rfl rfl rfl rfl rfl rfl

theorem cross_setBytes {a f} : Crosses h lanes (target arm b) ⟨"words.setBytes", [.dat a], f, 1⟩ ⟨.setBytes C.bytes, [.bytes (.dat a)], [], 9, []⟩ := by
  have m : C.bytes ∈ [33, 48, 66] := by have := bytes_mem h; simp; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun _ => s!"setBytes{C.bytes}") none (fun _ => [resultAt f, bytesAt a C.bytes]) none (by both h <;> kernel_rfl)
    (fun _ _ => lay_two (.inl ⟨_, _, rfl⟩)) fun R Q sh known _ ι ν s _ _ pre => ⟨bound_set m fun _ => give_bytes, ?_⟩
  have l : (s.env a).asBytes.length = C.bytes := by simpa [Rel.pre, In.read, value, byteWords] using pre
  exact via_bytes h (texts_act (arm := arm) h (.setBytes C.bytes) (.bits, fn s!"setBytes{C.bytes}" [.o 9, .i C.bytes 1], fun _ => True) (by simp only [texts, if_pos m]; exact .head _)) (by have := bytes_mem h; omega)
    (.inl ⟨_, rfl, l⟩) (fun z => by simp [input_bytes _ _ _ _ l, In.read, value]) trivial (fun _ _ => rfl) fun _ => rfl

theorem cross_setBytes' {n r f} (n0 : 0 < n) (l : r.length = n) (sm : r.all (fun | .dat _ => true | .const b => b < 256 | _ => false)) (hn : n ∈ [33, C.bytes]) :
    Crosses h lanes (target arm b) ⟨"words.setBytes", .items n :: r, f, 1⟩ ⟨.setBytes n, r.map .word, [], 9, []⟩ := by
  subst l
  have m : r.length ∈ [33, 48, 66] := by have := bytes_mem h; simp at hn ⊢; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun _ => s!"setBytes{r.length}") none (fun _ => [resultAt f, itemsAt r 1]) none (by both h <;> kernel_rfl)
    (fun _ _ => lay_two (.inr ⟨_, rfl⟩)) fun R Q sh known _ ι ν s e y pre => ⟨bound_set m fun k => by simpa using give_items (k := k) (r := []) (.inl rfl) n0 (plain_items sm), ?_⟩
  obtain ⟨K, p, -⟩ := before_data (by decide) one_pos e y
  have p : ∀ b ∈ r.map (·.ideal ι), ∃ n < 256, b = [n] := by
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_length_pos n0
    simp only [List.map_cons, asks] at p; exact p.2.2
  exact via_bytes h (texts_act (arm := arm) h (.setBytes r.length) (.bits, fn s!"setBytes{r.length}" [.o 9, .i r.length 1], fun _ => True) (by simp only [texts, if_pos m]; exact .head _)) n0
    (.inr ⟨_, rfl, rfl⟩) (fun z => (input_items ..).trans (read_items K (List.subset_cons_self ..) sm p)) trivial (fun _ _ => rfl) fun _ => rfl

theorem bound_left (h : Pair C F) {n args f g} (hn : n < 128) (e : ∀ k, give false k (arr (n + 1) 8) (cut 8) args = some (g, [])) :
    Bound F.name (pkg arm) s!"leftmost{C.bits}_{n + 1}" none ⟨[1], false, none, "second"⟩ ⟨"curve.leftmost", args, f, 1⟩ [resultAt f, g] none := by
  have := sited_left arm (F.name, C.bits) (by both h; exacts [.head _, .tail _ (.head _)])
  exact (this.2 n hn).bound (k := ⟨_, _, _, _⟩) (g := [(0, resultAt f), (1, g)]) (n := f + 1) (by simp [hand, leftSite, e, this.1, resultAt, List.zipIdx_cons, guard]) rfl rfl rfl rfl rfl rfl rfl

theorem left_acts (h : Pair C F) {n} (hn : n < 128) : ActsOn (Text.bits.program arm) (fn s!"leftmost{C.bits}_{n + 1}" [.o 9, .i (n + 1) 1]) (·.length = n + 1) (Rel.flat C.toParams F .leftmost) :=
  texts_act (arm := arm) h .leftmost (.bits, _, _) (List.mem_map_of_mem (List.mem_range.2 hn))

theorem cross_leftmost {a f} : Crosses h lanes (target arm b) ⟨"curve.leftmost", [.dat a], f, 1⟩ ⟨.leftmost, [.bytes (.dat a)], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun env => s!"leftmost{C.bits}_{(env a).asBytes.length - 1 + 1}") none (p := ⟨[1], false, none, "second"⟩) (fun env => [resultAt f, bytesAt a ((env a).asBytes.length - 1 + 1)]) none (by both h <;> kernel_rfl)
    (fun _ _ => lay_two (.inl ⟨_, _, rfl⟩)) fun R Q sh known _ ι ν s _ _ pre => ?_
  have l : 1 ≤ (s.env a).asBytes.length ∧ (s.env a).asBytes.length ≤ 128 := by simpa [Rel.pre, In.read, value, byteWords] using pre
  have lt : (s.env a).asBytes.length - 1 < 128 := by omega
  have e : (s.env a).asBytes.length = (s.env a).asBytes.length - 1 + 1 := by omega
  exact ⟨bound_left h lt fun _ => give_bytes, via_bytes h (left_acts h lt) (by omega) (.inl ⟨_, rfl, e⟩) (fun z => by simp [input_bytes _ _ _ _ e, In.read, value])
    (by simpa [In.read, value, byteWords] using e) (fun _ _ => rfl) fun _ => rfl⟩

theorem cross_leftmost' {n r f} (n0 : 0 < n) (l : r.length = n) (sm : r.all (fun | .dat _ => true | .const b => b < 256 | _ => false)) :
    Crosses h lanes (target arm b) ⟨"curve.leftmost", .items n :: r, f, 1⟩ ⟨.leftmost, r.map .word, [], 9, []⟩ := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun _ => s!"leftmost{C.bits}_{n + 1}") none (p := ⟨[1], false, none, "second"⟩) (fun _ => [resultAt f, itemsAt r 1]) none (by both h <;> kernel_rfl)
    (fun _ _ => lay_two (.inr ⟨_, rfl⟩)) fun R Q sh known _ ι ν s e y pre => ?_
  have len : ((r.map In.word).map (In.read s.mem s.env)).flatten.length = n + 1 := by simp [Function.comp_def, In.read, l]
  have lt : n < 128 := by have := len ▸ (pre.2 : ((r.map In.word).map (In.read s.mem s.env)).flatten.length ≤ 128); omega
  obtain ⟨K, p, -⟩ := before_data (by decide) one_pos e y
  have p : ∀ b ∈ r.map (·.ideal ι), ∃ n < 256, b = [n] := by
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_length_pos (l ▸ n0)
    simp only [List.map_cons, asks] at p; exact p.2.2
  exact ⟨bound_left h lt fun k => by simpa [l] using give_items (k := k) (r := []) (.inl rfl) (l ▸ n0) (plain_items sm),
    via_bytes h (left_acts h lt) n0 (.inr ⟨_, rfl, l⟩) (fun z => l ▸ (input_items ..).trans (read_items K (List.subset_cons_self ..) sm p)) len (fun _ _ => rfl) fun _ => rfl⟩

theorem cross_fillBytes {a f} : Crosses h lanes (target arm b) ⟨"words.fillBytes", [.dat a, .int (.ofNat C.bytes)], f, C.bytes⟩ ⟨.fillBytes C.bytes, [.words (.dat a)], [], 1, []⟩ := by
  have m : C.bytes ∈ [48, 66] := by simpa using bytes_mem h
  have n0 : 0 < C.bytes := by have := bytes_mem h; omega
  generalize C.bytes = n at m n0
  refine crosses_via (pkg_mem arm b) (text_prog arm .bits) (pkg_serving ..) (fun _ => s!"fillBytes{n}") none (p := ⟨[1], false, none, ""⟩) (fun _ => [numberOf (.dat a), eachAt f n 1]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [numberOf, eachAt]) (by simp [numberOf, eachAt, Given.data, Given.pointer]), by simp [numberOf, eachAt, Given.length]⟩) fun R Q sh known _ ι ν s _ _ _ =>
    ⟨(sited_fill arm _ n m).bound (k := ⟨_, _, _, _⟩) (g := [(0, numberOf (.dat a)), (1, eachAt f n 1)]) (n := f + n) (by simp [hand, twoSite, give_number, eachAt, T.unit, List.zipIdx_cons]) rfl rfl rfl rfl rfl rfl rfl,
      by simp [Sized, numberOf, eachAt, Given.bytes, Given.elements, Given.length], _, _, fun _ => Link.nine (value s.env (.dat a)).number, fun o => o 1, [], by simp [numberOf, eachAt],
      fun X _ _ => ⟨_, key_none _, rfl, .on (texts_act (arm := arm) h (.fillBytes n) (.bits, fn s!"fillBytes{n}" [.i 9, .o n 1], fun _ => True) (by simp only [texts, if_pos m]; exact .head _)) X, by matched'',
        fun z => by simp [fn, inputs, width, input_numberOf, List.zipIdx_cons], fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, eachAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
      fun t _ o v r c => post_each (y := o 1) (fun _ => rfl) (by simpa [eachAt, Given.bytes] using c.length 1 _ rfl) (fun a => c.rest a nofun) (by simp [c.env, numberOf, eachAt, Given.named, List.zipIdx_cons])
        (by simpa [Rel.holds, In.read, flat_single] using r)⟩

end NistP.GoSmall.Seam
