"""exe(NAME): the Lean executable tools/NAME: the variable NAME in capitals, else the one on the PATH, else the one in .lake/build/bin.
Importing the module appends .lake/build/bin to the PATH, for the programs that the caller starts."""
import os, shutil, sys
os.environ['PATH'] += os.pathsep + os.path.realpath(os.path.dirname(os.path.realpath(__file__)) + '/../.lake/build/bin')


def exe(name):
    return shutil.which(os.environ.get(name.upper(), name)) or sys.exit('%s is missing: run "lake build %s" in proofs/' % (name, name))
