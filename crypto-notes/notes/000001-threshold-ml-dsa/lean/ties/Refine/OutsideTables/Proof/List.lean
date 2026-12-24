import Refine.OutsideTables.Proof.List.Answer
namespace Refine.OutsideTables.Proof
open Sign

theorem listSteps_holds [outside_tables.Ext] : ListSteps := fun _ A _ _ _ out told hs hl fit ho =>
  ⟨fun _ e => start_spec A.words hs hl fit out ho e, fun hb _ e => seeds_spec A.words hs hl fit out told (by simpa using hb) e,
    fun i _ ex => ⟨fun _ => mask_step A hs hl fit out ho i ex, fun _ => open_step A hs hl fit out ho i ex told,
      fun _ => answer_step A hs hl fit out ho i ex told, fun _ => respond_step A hs hl fit out ho i ex,
      fun hb _ => show_step A.words hs hl fit out told (by simpa using hb) i ex⟩⟩

end Refine.OutsideTables.Proof
