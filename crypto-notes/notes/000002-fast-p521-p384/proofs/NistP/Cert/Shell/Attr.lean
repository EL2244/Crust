import Lean
/-! # Labels for the tactic `fn_run` -/
/-- A named constant list of words. -/
register_label_attr shell_const
/-- A closed fact, tried when a precondition has to be shown. -/
register_label_attr shell_fact
/-- A lemma to apply to every selection between two lists. -/
register_label_attr shell_sel
